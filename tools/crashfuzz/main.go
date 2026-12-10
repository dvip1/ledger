// crashfuzz: kill -9 the real ledger binary at random points under load, restart it, and check
// every device's /readings against the log of acknowledged readings.
//
// A reading answered 2xx must be present, bit-exact, once. A reading whose request failed
// (connection reset by the kill) may be present or absent. Nothing else may appear.
// Optional faults after a kill: append garbage to the newest journal segment (nothing may be lost)
// or cut its tail (readings of that process run become "maybe").
package main

import (
	"bufio"
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math"
	mrand "math/rand"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

type reading struct {
	ts int64
	s  [64]uint32
}

type device struct {
	srno  string
	raw   [8]byte
	gcm   cipher.AEAD
	nextT int64
	walk  [64]float64
	rng   *mrand.Rand
	mu    sync.Mutex
	acked map[int64]reading // 2xx
	maybe map[int64]reading // outcome unknown
}

var (
	bin     = flag.String("bin", "./bin/ledger", "server binary")
	dir     = flag.String("dir", "", "data directory (fresh)")
	port    = flag.Int("port", 18090, "port")
	ndev    = flag.Int("devices", 50, "devices")
	iters   = flag.Int("iters", 100, "kill/restart iterations")
	conns   = flag.Int("conns", 16, "client connections")
	seed    = flag.Int64("seed", time.Now().UnixNano(), "seed")
	maxRun  = flag.Int("maxrun", 1500, "max ms of load before the kill")
	quietP  = flag.Float64("quiet", 0.15, "probability of a >5 s quiet period (seal-all) before the kill")
	garbP   = flag.Float64("garbage", 0.1, "probability of appending garbage to the newest journal segment")
	cutP    = flag.Float64("cut", 0.1, "probability of cutting the newest journal segment's tail")
	rate    = flag.Int("rate", 5000, "readings per second over all connections")
	cpuWrap = flag.String("wrap", "", "command prefix for the server, e.g. 'taskset -c 0,1'")
)

var base string
var rng *mrand.Rand
var client = &http.Client{Timeout: 5 * time.Second, Transport: &http.Transport{MaxIdleConnsPerHost: 256, MaxConnsPerHost: 256}}

func die(code int) {
	if srv != nil && srv.Process != nil {
		srv.Process.Signal(os.Kill)
	}
	os.Exit(code)
}

func must(err error) {
	if err != nil {
		fmt.Println("FATAL:", err)
		die(2)
	}
}

func post(path, auth string, body []byte, ctype string) (int, []byte, error) {
	req, _ := http.NewRequest("POST", base+path, bytes.NewReader(body))
	req.Header.Set("Content-Type", ctype)
	if auth != "" {
		req.Header.Set("Authorization", "Bearer "+auth)
	}
	r, err := client.Do(req)
	if err != nil {
		return 0, nil, err
	}
	defer r.Body.Close()
	b, err := io.ReadAll(r.Body)
	return r.StatusCode, b, err
}

func get(path, auth string) (int, []byte, error) {
	req, _ := http.NewRequest("GET", base+path, nil)
	req.Header.Set("Authorization", "Bearer "+auth)
	r, err := client.Do(req)
	if err != nil {
		return 0, nil, err
	}
	defer r.Body.Close()
	b, err := io.ReadAll(r.Body)
	return r.StatusCode, b, err
}

var srv *exec.Cmd
var srvLog *os.File

func startServer() time.Duration {
	args := []string{}
	if *cpuWrap != "" {
		args = strings.Fields(*cpuWrap)
	}
	args = append(args, *bin, strconv.Itoa(*port), *dir)
	srv = exec.Command(args[0], args[1:]...)
	srv.Stdout = srvLog
	srv.Stderr = srvLog
	t0 := time.Now()
	must(srv.Start())
	for i := 0; i < 600; i++ {
		r, err := http.Get(base + "/api/v1/logger/health")
		if err == nil {
			r.Body.Close()
			if r.StatusCode == 200 {
				return time.Since(t0)
			}
		}
		time.Sleep(20 * time.Millisecond)
	}
	fmt.Println("FATAL: server did not become healthy; see server log")
	die(2)
	return 0
}

func killServer() {
	srv.Process.Signal(os.Kill)
	srv.Wait()
	client.CloseIdleConnections()
}

func f32(x float64) uint32 { return math.Float32bits(float32(x)) }

func (d *device) makeReading() reading {
	var r reading
	r.ts = d.nextT
	d.nextT++
	for i := 0; i < 64; i++ {
		switch {
		case i < 40: // two-decimal random walk
			d.walk[i] += float64(d.rng.Intn(201)-100) / 100
			r.s[i] = f32(math.Round(d.walk[i]*100) / 100)
		case i < 48: // three decimals, sometimes negative zero
			if d.rng.Intn(50) == 0 {
				r.s[i] = 0x80000000
			} else {
				r.s[i] = f32(float64(d.rng.Intn(2000001)-1000000) / 1000)
			}
		case i < 56: // random finite bits (including subnormals)
			for {
				u := d.rng.Uint32()
				if (u>>23)&0xff != 0xff {
					r.s[i] = u
					break
				}
			}
		default: // constant
			r.s[i] = f32(float64(i) * 1.5)
		}
	}
	return r
}

func (d *device) packet(r reading) []byte {
	pt := make([]byte, 264)
	binary.LittleEndian.PutUint64(pt, uint64(r.ts))
	for i := 0; i < 64; i++ {
		binary.LittleEndian.PutUint32(pt[8+4*i:], r.s[i])
	}
	p := make([]byte, 21, 301)
	p[0] = 1
	copy(p[1:9], d.raw[:])
	rand.Read(p[9:21])
	return d.gcm.Seal(p, p[9:21], pt, p[0:9])
}

// raw keep-alive connection with one request in flight
type rawConn struct {
	c net.Conn
	r *bufio.Reader
}

func dial() (*rawConn, error) {
	c, err := net.Dial("tcp", fmt.Sprintf("127.0.0.1:%d", *port))
	if err != nil {
		return nil, err
	}
	return &rawConn{c, bufio.NewReader(c)}, nil
}

func (rc *rawConn) send(pkt []byte) (int, error) {
	var b bytes.Buffer
	fmt.Fprintf(&b, "POST /api/v1/logger/data HTTP/1.1\r\nHost: x\r\nContent-Type: application/octet-stream\r\nContent-Length: %d\r\n\r\n", len(pkt))
	b.Write(pkt)
	if _, err := rc.c.Write(b.Bytes()); err != nil {
		return 0, err
	}
	resp, err := http.ReadResponse(rc.r, nil)
	if err != nil {
		return 0, err
	}
	io.Copy(io.Discard, resp.Body)
	resp.Body.Close()
	return resp.StatusCode, nil
}

// load sends readings until stop is closed. Each connection owns a slice of devices.
func load(devs []*device, stop chan struct{}) (sent, acked, unknown int) {
	var wg sync.WaitGroup
	var mu sync.Mutex
	for w := 0; w < *conns; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			var mine []*device
			for i := w; i < len(devs); i += *conns {
				mine = append(mine, devs[i])
			}
			if len(mine) == 0 {
				return
			}
			rc, err := dial()
			if err != nil {
				return
			}
			defer rc.c.Close()
			var s, a, u int
			gap := time.Duration(int64(time.Second) * int64(*conns) / int64(*rate))
			next := time.Now()
			for k := 0; ; k++ {
				if d := time.Until(next); d > 0 {
					time.Sleep(d)
				}
				next = next.Add(gap)
				select {
				case <-stop:
					mu.Lock()
					sent += s
					acked += a
					unknown += u
					mu.Unlock()
					return
				default:
				}
				d := mine[k%len(mine)]
				d.mu.Lock()
				r := d.makeReading()
				pkt := d.packet(r)
				s++
				st, err := rc.send(pkt)
				if err != nil {
					d.maybe[r.ts] = r
					u++
					d.mu.Unlock()
					mu.Lock()
					sent += s
					acked += a
					unknown += u
					mu.Unlock()
					<-stop
					return
				}
				if st/100 == 2 {
					d.acked[r.ts] = r
					a++
				} else {
					fmt.Printf("FAIL: device %s ts %d: status %d during load\n", d.srno, r.ts, st)
					die(1)
				}
				d.mu.Unlock()
			}
		}(w)
	}
	wg.Wait()
	return
}

type jreading struct {
	Timestamp int64             `json:"timestamp"`
	Sensors   []json.RawMessage `json:"sensors"`
}

func parseSensors(xs []json.RawMessage) ([64]uint32, error) {
	var out [64]uint32
	if len(xs) != 64 {
		return out, fmt.Errorf("%d sensors", len(xs))
	}
	for i, x := range xs {
		s := string(x)
		if s == "null" {
			out[i] = 0x7fc00000
			continue
		}
		f, err := strconv.ParseFloat(s, 32)
		if err != nil {
			return out, fmt.Errorf("sensor %d: %q: %v", i, s, err)
		}
		out[i] = math.Float32bits(float32(f))
	}
	return out, nil
}

// verify reads every device back and checks it against the logs. Readings found among "maybe"
// become acked (they are durable now). Returns the number of readings checked.
func verify(devs []*device, at string) int {
	total := 0
	for _, d := range devs {
		var got []jreading
		from := int64(0)
		for {
			st, body, err := get(fmt.Sprintf("/api/v1/devices/%s/readings?from=%d&to=%d&limit=1000", d.srno, from, int64(1)<<62), at)
			if err != nil || st != 200 {
				fmt.Printf("FAIL: readings %s: status %d err %v\n", d.srno, st, err)
				die(1)
			}
			var v struct{ Readings []jreading }
			if err := json.Unmarshal(body, &v); err != nil {
				fmt.Printf("FAIL: readings %s: bad JSON: %v\n", d.srno, err)
				die(1)
			}
			got = append(got, v.Readings...)
			if len(v.Readings) < 1000 {
				break
			}
			from = v.Readings[len(v.Readings)-1].Timestamp + 1
		}
		seen := map[int64]bool{}
		prev := int64(math.MinInt64)
		for _, g := range got {
			if g.Timestamp <= prev {
				fmt.Printf("FAIL: %s: timestamps not strictly increasing (%d after %d)\n", d.srno, g.Timestamp, prev)
				die(1)
			}
			prev = g.Timestamp
			s, err := parseSensors(g.Sensors)
			if err != nil {
				fmt.Printf("FAIL: %s ts %d: %v\n", d.srno, g.Timestamp, err)
				die(1)
			}
			want, ok := d.acked[g.Timestamp]
			if !ok {
				want, ok = d.maybe[g.Timestamp]
				if !ok {
					fmt.Printf("FAIL: %s: reading ts %d was never sent\n", d.srno, g.Timestamp)
					die(1)
				}
				d.acked[g.Timestamp] = want
				delete(d.maybe, g.Timestamp)
			}
			if s != want.s {
				for i := range s {
					if s[i] != want.s[i] {
						fmt.Printf("FAIL: %s ts %d sensor %d: got %08x want %08x\n", d.srno, g.Timestamp, i, s[i], want.s[i])
						break
					}
				}
				die(1)
			}
			seen[g.Timestamp] = true
		}
		var missing []int64
		for ts := range d.acked {
			if !seen[ts] {
				missing = append(missing, ts)
			}
		}
		if len(missing) > 0 {
			sort.Slice(missing, func(i, j int) bool { return missing[i] < missing[j] })
			fmt.Printf("FAIL: %s: %d acknowledged readings missing, first ts %d (got %d readings)\n", d.srno, len(missing), missing[0], len(got))
			die(1)
		}
		// unseen maybes are now known lost: the device would resend with a newer ts anyway
		d.maybe = map[int64]reading{}
		// /latest must be the newest reading
		if len(got) > 0 {
			st, body, _ := get("/api/v1/devices/"+d.srno+"/latest", at)
			var l jreading
			if st != 200 || json.Unmarshal(body, &l) != nil || l.Timestamp != got[len(got)-1].Timestamp {
				fmt.Printf("FAIL: %s: /latest status %d body %.120s, want ts %d\n", d.srno, st, body, got[len(got)-1].Timestamp)
				die(1)
			}
			s, err := parseSensors(l.Sensors)
			if err != nil || s != d.acked[l.Timestamp].s {
				fmt.Printf("FAIL: %s: /latest sensors differ from the stored reading\n", d.srno)
				die(1)
			}
		}
		total += len(got)
	}
	return total
}

func newestSegment() string {
	ms, _ := filepath.Glob(filepath.Join(*dir, "journal", "seg-*"))
	sort.Strings(ms)
	if len(ms) == 0 {
		return ""
	}
	return ms[len(ms)-1]
}

func main() {
	flag.Parse()
	if *dir == "" {
		fmt.Println("need -dir")
		os.Exit(2)
	}
	rng = mrand.New(mrand.NewSource(*seed))
	fmt.Printf("crashfuzz seed=%d devices=%d iters=%d\n", *seed, *ndev, *iters)
	base = fmt.Sprintf("http://127.0.0.1:%d", *port)
	os.RemoveAll(*dir)
	var err error
	srvLog, err = os.OpenFile(*dir+".server.log", os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0o644)
	must(err)
	startServer()

	email := fmt.Sprintf("fuzz%d@example.com", *seed)
	st, _, err := post("/api/v1/auth/signup", "", []byte(`{"email":"`+email+`","password":"pw-fuzz"}`), "application/json")
	if err != nil || st/100 != 2 {
		fmt.Println("FATAL: signup", st, err)
		die(2)
	}
	_, b, _ := post("/api/v1/auth/login", "", []byte(`{"email":"`+email+`","password":"pw-fuzz"}`), "application/json")
	var lg struct{ Access_token string }
	json.Unmarshal(b, &lg)
	at := lg.Access_token
	_, b, _ = post("/api/v1/tokens", at, []byte(`{"name":"fuzz"}`), "application/json")
	var tk struct{ Token string }
	json.Unmarshal(b, &tk)

	now := time.Now().Unix()
	devs := make([]*device, *ndev)
	for i := range devs {
		var raw [8]byte
		rand.Read(raw[:])
		d := &device{srno: hex.EncodeToString(raw[:]), raw: raw, nextT: now - 200000 + int64(i),
			acked: map[int64]reading{}, maybe: map[int64]reading{}, rng: mrand.New(mrand.NewSource(rng.Int63()))}
		body := fmt.Sprintf(`{"srno":"%s","device_name":"fz-%d","latitude":18.5,"longitude":73.8,"token":"%s"}`, d.srno, i, tk.Token)
		st, b, err := post("/api/v1/logger/register", "", []byte(body), "application/json")
		if err != nil || st/100 != 2 {
			fmt.Println("FATAL: register", st, err)
			die(2)
		}
		var kr struct{ Key string }
		json.Unmarshal(b, &kr)
		key, _ := base64.StdEncoding.DecodeString(kr.Key)
		blk, err := aes.NewCipher(key)
		must(err)
		d.gcm, _ = cipher.NewGCM(blk)
		for j := range d.walk {
			d.walk[j] = float64(rng.Intn(10000)) / 100
		}
		devs[i] = d
	}

	var maxRestart time.Duration
	totalAcked := 0
	for it := 1; it <= *iters; it++ {
		stop := make(chan struct{})
		var sent, acked, unknown int
		done := make(chan struct{})
		go func() { sent, acked, unknown = load(devs, stop); close(done) }()
		// kill points: mostly under load at a random time; sometimes after a quiet period
		// (5 s quiet seal-all) or with a very short run (kill right after the restart's first writes)
		quiet := rng.Float64() < *quietP
		var runMs int
		if rng.Intn(5) == 0 {
			runMs = rng.Intn(30)
		} else {
			runMs = rng.Intn(*maxRun)
		}
		time.Sleep(time.Duration(runMs) * time.Millisecond)
		if quiet {
			close(stop)
			<-done
			time.Sleep(time.Duration(5500+rng.Intn(1500)) * time.Millisecond)
			killServer()
		} else {
			killServer() // mid-load: requests are in flight
			close(stop)
			<-done
		}
		fault := "none"
		if seg := newestSegment(); seg != "" {
			x := rng.Float64()
			if x < *garbP {
				f, _ := os.OpenFile(seg, os.O_APPEND|os.O_WRONLY, 0)
				g := make([]byte, 1+rng.Intn(300))
				rand.Read(g)
				f.Write(g)
				f.Close()
				fault = fmt.Sprintf("garbage+%d", len(g))
			} else if x < *garbP+*cutP {
				fi, _ := os.Stat(seg)
				if fi.Size() > 0 {
					cut := 1 + rng.Int63n(min64(fi.Size(), 2000))
					os.Truncate(seg, fi.Size()-cut)
					fault = fmt.Sprintf("cut-%d", cut)
					// readings of this process run may be lost: everything not yet verified becomes "maybe".
					// (Sealed pages written before the cut still hold theirs; those will be found.)
					for _, d := range devs {
						for ts, r := range d.acked {
							if ts >= d.verifiedUpTo() {
								d.maybe[ts] = r
								delete(d.acked, ts)
							}
						}
					}
				}
			}
		}
		rt := startServer()
		if rt > maxRestart {
			maxRestart = rt
		}
		n := verify(devs, at)
		for _, d := range devs {
			d.markVerified()
		}
		totalAcked += acked
		fmt.Printf("iter %3d: run %4d ms quiet=%-5v sent %5d acked %5d unknown %2d fault %-12s restart %4d ms, verified %d readings\n",
			it, runMs, quiet, sent, acked, unknown, fault, rt.Milliseconds(), n)
	}
	killServer()
	fmt.Printf("PASS: %d iterations, %d readings acknowledged, all present and bit-exact; max restart %d ms\n", *iters, totalAcked, maxRestart.Milliseconds())
}

func min64(a, b int64) int64 {
	if a < b {
		return a
	}
	return b
}

// verified watermark: readings with ts below it were seen after a restart
var verifiedMu sync.Mutex
var verified = map[*device]int64{}

func (d *device) verifiedUpTo() int64 { verifiedMu.Lock(); defer verifiedMu.Unlock(); return verified[d] }
func (d *device) markVerified()       { verifiedMu.Lock(); verified[d] = d.nextT; verifiedMu.Unlock() }
