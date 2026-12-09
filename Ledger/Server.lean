import Ledger.Bytes
import Ledger.Http
import Ledger.Json
import Ledger.Sha256
import Ledger.Render
import Ledger.World
/-! Request handling. `batch` is called by the C loop once per iteration with every ready
connection's buffered bytes; it returns the responses and the file bytes C must write before
sending any of them. -/
namespace Ledger

/-- What C must do after a batch. Field order is part of the C ABI (c/uring.c `BO_*`). -/
structure BatchOut where
  resp    : ByteArray   -- concatenated responses
  roffs   : ByteArray   -- per connection: fd u32, consumed u32, respLen u32, flags u32
  journal : ByteArray
  catalog : ByteArray
  pages   : ByteArray
  pidx    : ByteArray
  ctl     : ByteArray   -- jseg u32, retireBelow u32

/-- Accumulated outputs of one batch. -/
structure Out where
  resp    : ByteArray
  jrec    : ByteArray   -- journal records of this batch (framed at the end)
  catalog : ByteArray

/-! Responses -/

def statusText : Nat → String
  | 200 => "OK" | 201 => "Created" | 204 => "No Content" | 400 => "Bad Request"
  | 401 => "Unauthorized" | 403 => "Forbidden" | 404 => "Not Found" | 405 => "Method Not Allowed"
  | 409 => "Conflict" | 413 => "Payload Too Large" | 431 => "Request Header Fields Too Large"
  | 501 => "Not Implemented" | 505 => "HTTP Version Not Supported" | _ => "Error"

def resp204 : ByteArray := "HTTP/1.1 204 No Content\r\n\r\n".toUTF8

/-- Status with an empty body (keep-alive). -/
def pushStatus (o : ByteArray) (st : Nat) : ByteArray :=
  if st == 204 then o ++ resp204 else
  pushStr (pushStr (pushNat (pushStr o "HTTP/1.1 ") st) (" " ++ statusText st)) "\r\nContent-Length: 0\r\n\r\n"

/-- Status with a body. -/
def pushBody (o : ByteArray) (st : Nat) (ctype : String) (body : ByteArray) : ByteArray :=
  let o := pushStr (pushStr (pushNat (pushStr o "HTTP/1.1 ") st) (" " ++ statusText st)) "\r\nContent-Type: "
  let o := pushStr (pushNat (pushStr (pushStr o ctype) "\r\nContent-Length: ") body.size) "\r\n\r\n"
  o ++ body

def pushJson (o : ByteArray) (st : Nat) (body : ByteArray) : ByteArray := pushBody o st "application/json" body

def respErrClose (st : Nat) : ByteArray :=
  pushStr (pushNat "HTTP/1.1 ".toUTF8 st) (" " ++ statusText st ++ "\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")

/-! Access tokens: b64u(user u32 ‖ exp u64 ‖ rnd 8) "." b64u(HMAC-SHA256(secret, payload)) -/

def tokenTtl : UInt64 := 7 * 86400

def mintAccess (secret : ByteArray) (user : Nat) (exp : UInt64) (rnd : ByteArray) : ByteArray :=
  let payload := pushSlice (push64 (push32 .empty user.toUInt32) exp) rnd 0 8
  pushB64u ((pushB64u .empty payload).push 46) (Sha256.hmac secret payload)

def verifyAccess (secret : ByteArray) (now : UInt64) (b : ByteArray) (off len : Nat) : Option Nat :=
  let dot := Http.findByte b 46 off (off + len)
  if dot == off + len then none else
  match parseB64u b off (dot - off), parseB64u b (dot + 1) (off + len - dot - 1) with
  | some payload, some mac =>
    if payload.size != 20 || !Sha256.ctEq (Sha256.hmac secret payload) mac then none
    else if rd64 payload 4 ≤ now then none
    else some (rd32 payload 0).toNat
  | _, _ => none

/-! Request context -/

structure Ctx where
  b   : ByteArray
  r   : Http.Req
  now : UInt64

def Ctx.pathIs (c : Ctx) (s : String) : Bool :=
  c.r.pathEnd - c.r.pathStart == s.utf8ByteSize && sliceEq c.b c.r.pathStart s.toUTF8

def Ctx.pathHas (c : Ctx) (pre : String) : Bool :=
  c.r.pathEnd - c.r.pathStart ≥ pre.utf8ByteSize && sliceEq c.b c.r.pathStart pre.toUTF8

def Ctx.json (c : Ctx) : Option (Array (String × Json.Val)) :=
  Json.object c.b c.r.bodyStart (c.r.bodyStart + c.r.bodyLen)

def Ctx.user (c : Ctx) (w : World) : Option Nat :=
  if c.r.authLen == 0 then none else
  match verifyAccess w.secret c.now c.b c.r.authStart c.r.authLen with
  | some u => if u < w.users.size then some u else none
  | none => none

/-- Query parameter `name` as an integer (up to 18 digits, optional leading '-'). -/
def Ctx.queryInt (c : Ctx) (name : String) : Option Int := Id.run do
  let b := c.b
  let mut i := c.r.pathEnd + 1
  let stop := c.r.targetEnd
  let key := name.toUTF8
  for _ in [0:32] do
    if i ≥ stop then return none
    let amp := Http.findByte b 38 i stop
    let eq := Http.findByte b 61 i amp
    if eq - i == key.size && sliceEq b i key && eq < amp then
      let neg := b.get! (eq+1) == 45
      let s := if neg then eq + 2 else eq + 1
      if amp - s > 18 || amp ≤ s then return none
      let mut v : Int := 0
      for j in [s:amp] do
        let ch := b.get! j
        if ch < 48 || ch > 57 then return none
        v := v * 10 + (ch - 48).toNat
      return some (if neg then -v else v)
    i := amp + 1
  return none

/-! Signup / login / tokens -/

def handleSignup (w : World) (c : Ctx) (o : Out) : IO (World × Out) := do
  let some j := c.json | return (w, { o with resp := pushStatus o.resp 400 })
  let (some email, some pw) := (Json.getStr? j "email", Json.getStr? j "password")
    | return (w, { o with resp := pushStatus o.resp 400 })
  if email.isEmpty || pw.isEmpty || email.utf8ByteSize > 320 then
    return (w, { o with resp := pushStatus o.resp 400 })
  if w.emails.contains email then return (w, { o with resp := pushStatus o.resp 409 })
  let salt ← randomBytes 16
  let ev := Event.signup email salt (scrypt pw.toUTF8 salt)
  return (w.applyEvent ev, { o with resp := pushJson o.resp 201 "{}".toUTF8,
                                    catalog := pushFrame o.catalog (encodeEventPayload ev) })

def handleLogin (w : World) (c : Ctx) (o : Out) : IO (World × Out) := do
  let some j := c.json | return (w, { o with resp := pushStatus o.resp 400 })
  let (some email, some pw) := (Json.getStr? j "email", Json.getStr? j "password")
    | return (w, { o with resp := pushStatus o.resp 400 })
  let some u := w.emails[email]? | return (w, { o with resp := pushStatus o.resp 401 })
  let some usr := w.users[u]? | return (w, { o with resp := pushStatus o.resp 401 })
  if !Sha256.ctEq (scrypt pw.toUTF8 usr.salt) usr.hash then
    return (w, { o with resp := pushStatus o.resp 401 })
  let rnd ← randomBytes 8
  let tok := mintAccess w.secret u (c.now + tokenTtl) rnd
  let body := pushStr (pushStr "{\"access_token\":\"".toUTF8 (String.fromUTF8? tok |>.getD "")) "\"}"
  return (w, { o with resp := pushJson o.resp 200 body })

def handleTokenNew (w : World) (u : Nat) (c : Ctx) (o : Out) : IO (World × Out) := do
  let name := (c.json.bind (Json.getStr? · "name")).getD ""
  let secret ← randomBytes 16
  let id := w.toks.size
  let ev := Event.tokNew u secret name
  let w := w.applyEvent ev
  let tokStr := (w.toks[id]?.map (·.secret)).getD ""
  let body := pushStr (pushStr (pushNat "{\"id\":\"".toUTF8 id) "\",\"token\":\"") (tokStr ++ "\"}")
  return (w, { o with resp := pushJson o.resp 201 body, catalog := pushFrame o.catalog (encodeEventPayload ev) })

def handleTokenRevoke (w : World) (u : Nat) (c : Ctx) (o : Out) : World × Out :=
  let pre := "/api/v1/tokens/".utf8ByteSize
  match Http.parseDec c.b (c.r.pathStart + pre) c.r.pathEnd with
  | none => (w, { o with resp := pushStatus o.resp 404 })
  | some t =>
    if w.tokOwner t != some u then (w, { o with resp := pushStatus o.resp 404 })
    else if w.tokRevoked t then (w, { o with resp := pushStatus o.resp 204 })
    else
      let ev := Event.tokRevoke t
      (w.applyEvent ev, { o with resp := pushStatus o.resp 204, catalog := pushFrame o.catalog (encodeEventPayload ev) })

/-- `GET /api/v1/tokens`: the caller's tokens with device counts (dashboard). -/
def handleTokenList (w : World) (u : Nat) (o : Out) : Out := Id.run do
  let mut counts : Array Nat := Array.replicate w.toks.size 0
  for d in [0:w.nDevs] do
    let t := w.devTok d
    if w.tokOwner t == some u then counts := counts.modify t (· + 1)
  let mut body := "{\"tokens\":[".toUTF8
  let mut first := true
  for t in [0:w.toks.size] do
    let k := w.toks[t]!
    if k.owner == u then
      if !first then body := body.push 44
      first := false
      body := pushStr (pushNat (pushStr body "{\"id\":\"") t) "\",\"name\":"
      body := Json.pushStr body k.name
      body := pushStr (pushStr (pushStr body ",\"token\":\"") k.secret) "\",\"revoked\":"
      body := pushStr body (if k.revoked then "true" else "false")
      body := pushStr (pushNat (pushStr body ",\"devices\":") counts[t]!) "}"
  return { o with resp := pushJson o.resp 200 (pushStr body "]}") }

/-! Devices -/

/-- Parse the 16-hex srno at `b[off..off+16)` into the u64 key (8 raw bytes, little-endian). -/
def parseSrno (b : ByteArray) (off : Nat) : Option UInt64 :=
  (parseHex b off 8).map (rd64 · 0)

def pushSrno (o : ByteArray) (s : UInt64) : ByteArray := pushHex o (push64 .empty s)

def handleRegister (w : World) (c : Ctx) (o : Out) : IO (World × Out) := do
  let some j := c.json | return (w, { o with resp := pushStatus o.resp 400 })
  let some srnoS := Json.getStr? j "srno" | return (w, { o with resp := pushStatus o.resp 400 })
  let su := srnoS.toUTF8
  let some srno := (if su.size == 16 then parseSrno su 0 else none)
    | return (w, { o with resp := pushStatus o.resp 400 })
  let some tokS := Json.getStr? j "token" | return (w, { o with resp := pushStatus o.resp 400 })
  let some t := w.tokIdx[tokS]? | return (w, { o with resp := pushStatus o.resp 403 })
  if w.tokRevoked t then return (w, { o with resp := pushStatus o.resp 403 })
  let lat := (Json.get? j "latitude" >>= Json.Val.toFloat?)
  let lon := (Json.get? j "longitude" >>= Json.Val.toFloat?)
  let okRange (v : Option Float) (lim : Float) := match v with
    | some x => -lim ≤ x && x ≤ lim
    | none => true
  if !(okRange lat 90.0 && okRange lon 180.0) then return (w, { o with resp := pushStatus o.resp 400 })
  let name := (Json.getStr? j "device_name").getD ""
  let key ← randomBytes 16
  let ev := Event.devReg srno t key (lat.getD 0) (lon.getD 0) name
  let body := pushStr (pushBase64 "{\"key\":\"".toUTF8 key) "\"}"
  return (w.applyEvent ev, { o with resp := pushJson o.resp 200 body,
                                    catalog := pushFrame o.catalog (encodeEventPayload ev) })

/-- Readings are kept per device as 264-byte records: ts i64 ‖ 64 × f32 bits. -/
def recSize : Nat := 264

def pushReading (o : ByteArray) (h : ByteArray) (p : Nat) : ByteArray := Id.run do
  let mut o := pushInt (pushStr o "{\"timestamp\":") (rd64 h p).toInt64.toInt
  o := pushStr o ",\"sensors\":["
  for s in [0:64] do
    if s > 0 then o := o.push 44
    o := Render.pushF32 o (rd32 h (p + 8 + 4*s))
  return pushStr o "]}"

/-- First record index with ts ≥ lo (records sorted by ts). -/
def lowerBound (h : ByteArray) (n : Nat) (lo : Int) : Nat := Id.run do
  let mut a := 0
  let mut b := n
  for _ in [0:64] do
    if a < b then
      let m := (a + b) / 2
      if (rd64 h (recSize * m)).toInt64.toInt < lo then a := m + 1 else b := m
  return a

/-- The device named in `/api/v1/devices/{srno}/...`, if the caller owns it. -/
def ownedDev (w : World) (u : Nat) (c : Ctx) : Option Nat := do
  let pre := "/api/v1/devices/".utf8ByteSize
  let s ← parseSrno c.b (c.r.pathStart + pre)
  let d ← w.devIdx[s]?
  if w.devOwner d == some u then some d else none

def Ctx.suffixIs (c : Ctx) (s : String) : Bool :=
  let pre := "/api/v1/devices/".utf8ByteSize + 16
  c.r.pathEnd - c.r.pathStart == pre + s.utf8ByteSize && sliceEq c.b (c.r.pathStart + pre) s.toUTF8

def handleLatest (w : World) (d : Nat) (o : Out) : Out :=
  let h := w.hist[d]!
  let n := h.size / recSize
  if n == 0 then { o with resp := pushStatus o.resp 404 }
  else { o with resp := pushJson o.resp 200 (pushReading .empty h (recSize * (n - 1))) }

def handleReadings (w : World) (d : Nat) (c : Ctx) (o : Out) : Out := Id.run do
  let lo := (c.queryInt "from").getD (-(2^63 : Int))
  let hi := (c.queryInt "to").getD (2^63 - 1 : Int)
  let lim := match c.queryInt "limit" with
    | some l => if l < 0 then 0 else min l.toNat 1000
    | none => 1000
  let h := w.hist[d]!
  let n := h.size / recSize
  let mut i := lowerBound h n lo
  let mut body := "{\"readings\":[".toUTF8
  let mut cnt := 0
  for _ in [0:lim] do
    if i < n && (rd64 h (recSize * i)).toInt64.toInt ≤ hi then
      if cnt > 0 then body := body.push 44
      body := pushReading body h (recSize * i)
      cnt := cnt + 1
      i := i + 1
  return { o with resp := pushJson o.resp 200 (pushStr body "]}") }

/-- `GET /api/v1/devices`: the caller's devices (dashboard). -/
def handleDeviceList (w : World) (u : Nat) (now : UInt64) (o : Out) : Out := Id.run do
  let mut body := "{\"devices\":[".toUTF8
  let mut first := true
  for d in [0:w.nDevs] do
    if w.devOwner d == some u then
      let v := w.devs[d]!
      if !first then body := body.push 44
      first := false
      body := pushStr (pushSrno (pushStr body "{\"srno\":\"") v.srno) "\",\"name\":"
      body := Json.pushStr body v.name
      body := pushStr (pushNat (pushStr body ",\"token\":\"") (w.devTok d)) "\",\"last\":"
      let ts := (w.lastTs d).toInt
      let never := ts < -(2^62 : Int)
      body := if never then pushStr body "null" else pushInt body ts
      body := pushStr (pushInt (pushStr body ",\"age\":") (if never then -1 else (now.toNat : Int) - ts)) "}"
  return { o with resp := pushJson o.resp 200 (pushStr body "]}") }

/-! The data path (pure). -/

inductive Ingest
  | accepted (d : Nat) (ts : Int64)
  | rejected (status : Nat)

/-- Validate, authenticate, and accept one 301-byte packet at `b[off, off+len)`. -/
def ingestOne (w : World) (b : ByteArray) (off len : Nat) (now : UInt64) : World × ByteArray × Ingest :=
  if len != 301 || b.get! off != 1 then (w, .empty, .rejected 400) else
  match w.devIdx[rd64 b (off+1)]? with
  | none => (w, .empty, .rejected 404)
  | some d =>
    if w.tokRevoked (w.devTok d) then (w, .empty, .rejected 403) else
    let pt := gcmOpenPkt w.keys (16 * d).toUSize b off.toUSize
    if pt.size != recSize then (w, .empty, .rejected 400) else
    let ts := (rd64 pt 0).toInt64
    if ts ≤ w.lastTs d then (w, .empty, .rejected 409)
    else if ts.toInt > now.toNat + 86400 then (w, .empty, .rejected 400)
    else
      let w := w.setLastTs d ts
      let w := { w with hist := w.hist.modify d (· ++ pt), accepted := w.accepted + 1 }
      (w, pt, .accepted d ts)

def handleData (w : World) (c : Ctx) (o : Out) : World × Out :=
  match ingestOne w c.b c.r.bodyStart c.r.bodyLen c.now with
  | (w, _, .rejected st) => (w, { o with resp := pushStatus o.resp st })
  | (w, pt, .accepted d _) =>
    -- journal record: kind 1 | dev u32 | 264 raw bytes
    let jrec := pushSlice (push32 (o.jrec.push 1) d.toUInt32) pt 0 recSize
    (w, { o with resp := o.resp ++ resp204, jrec })

def healthBody (w : World) : ByteArray :=
  pushStr (pushNat (pushStr (pushNat "{\"status\":\"ok\",\"devices\":".toUTF8 w.nDevs) ",\"accepted\":")
    w.accepted) "}"

/-- Route one request. -/
def handle (w : World) (c : Ctx) (o : Out) : IO (World × Out) := do
  let w := { w with requests := w.requests + 1 }
  let m := c.r.method
  if m == .post && c.pathIs "/api/v1/logger/data" then return handleData w c o
  if c.pathIs "/api/v1/logger/health" then return (w, { o with resp := pushJson o.resp 200 (healthBody w) })
  if m == .post && c.pathIs "/api/v1/logger/register" then return ← handleRegister w c o
  if m == .post && c.pathIs "/api/v1/auth/signup" then return ← handleSignup w c o
  if m == .post && c.pathIs "/api/v1/auth/login" then return ← handleLogin w c o
  let isTokens := c.pathIs "/api/v1/tokens"
  let isTokenId := c.pathHas "/api/v1/tokens/"
  let isDevices := c.pathIs "/api/v1/devices"
  let isDevice := c.pathHas "/api/v1/devices/"
  if !(isTokens || isTokenId || isDevices || isDevice) then
    return (w, { o with resp := pushStatus o.resp 404 })
  let some u := c.user w | return (w, { o with resp := pushStatus o.resp 401 })
  if isTokens && m == .post then return ← handleTokenNew w u c o
  if isTokens && m == .get then return (w, handleTokenList w u o)
  if isTokenId && m == .delete then return handleTokenRevoke w u c o
  if isDevices && m == .get then return (w, handleDeviceList w u c.now o)
  if isDevice && m == .get then
    match ownedDev w u c with
    | none => return (w, { o with resp := pushStatus o.resp 404 })
    | some d =>
      if c.suffixIs "/latest" then return (w, handleLatest w d o)
      if c.suffixIs "/readings" then return (w, handleReadings w d c o)
      return (w, { o with resp := pushStatus o.resp 404 })
  return (w, { o with resp := pushStatus o.resp 405 })

/-- Serve every complete request in `b[start, stop)`; returns bytes consumed and close flag. -/
def serveConn (w : World) (b : ByteArray) (start stop : Nat) (now : UInt64) (o : Out) :
    (fuel : Nat) → IO (World × Out × Nat × Bool)
  | 0 => pure (w, o, 0, false)
  | fuel+1 => do
    match Http.parse b start stop with
    | .wait => pure (w, o, 0, false)
    | .reject st => pure (w, { o with resp := o.resp ++ respErrClose st }, stop - start, true)
    | .req r =>
      let (w, o) ← handle w { b, r, now } o
      if r.close then return (w, o, r.total, true)
      let (w, o, n, cl) ← serveConn w b (start + r.total) stop now o fuel
      return (w, o, r.total + n, cl)

def segBytes : Nat := 64 * 1024 * 1024

@[export lg_batch]
def batch (w : World) (inp : ByteArray) (offs : ByteArray) (now _ms : UInt64) : IO (World × BatchOut) := do
  let n := offs.size / 12
  let mut w := w
  let mut o : Out := { resp := .emptyWithCapacity 4096, jrec := .empty, catalog := .empty }
  let mut roffs := ByteArray.emptyWithCapacity (n * 16)
  for i in [0:n] do
    let fd := rd32 offs (12*i)
    let st := (rd32 offs (12*i+4)).toNat
    let len := (rd32 offs (12*i+8)).toNat
    let before := o.resp.size
    let (w', o', used, cl) ← serveConn w inp st (st + len) now o (len / 16 + 1)
    w := w'; o := o'
    roffs := push32 (push32 (push32 (push32 roffs fd) used.toUInt32) (o.resp.size - before).toUInt32)
      (if cl then 1 else 0)
  let journal := if o.jrec.size == 0 then ByteArray.empty else pushFrame .empty o.jrec
  -- rotate the journal segment when it is full
  if w.jsize + journal.size > segBytes && w.jsize > 0 then
    w := { w with jseg := w.jseg + 1, jsize := 0 }
  w := { w with jsize := w.jsize + journal.size }
  let ctl := push32 (push32 .empty w.jseg) w.lowSeg
  return (w, { resp := o.resp, roffs, journal, catalog := o.catalog, pages := .empty, pidx := .empty, ctl })

@[extern "lg_run"]
opaque run (w : World) (dir : @& String) (port : UInt32) (seg lowSeg : UInt32) : IO Unit

end Ledger
