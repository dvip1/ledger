import Ledger.Bytes
import Ledger.Http
/-! The batch entry point called by the C loop once per iteration (M1 skeleton). -/
namespace Ledger

structure World where
  requests : Nat := 0

/-- What C must do after a batch. Field order is part of the C ABI (c/uring.c `BO_*`). -/
structure BatchOut where
  resp    : ByteArray   -- concatenated responses
  roffs   : ByteArray   -- per connection: fd u32, consumed u32, respLen u32, flags u32
  journal : ByteArray
  catalog : ByteArray
  pages   : ByteArray
  pidx    : ByteArray
  ctl     : ByteArray   -- jseg u32, retireBelow u32 (empty = unchanged)

def respHealth : ByteArray :=
  "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 15\r\n\r\n{\"status\":\"ok\"}".toUTF8
def resp204 : ByteArray := "HTTP/1.1 204 No Content\r\n\r\n".toUTF8
def resp404 : ByteArray := "HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\n\r\n".toUTF8
def respErr (st : Nat) : ByteArray :=
  pushStr (pushNat "HTTP/1.1 ".toUTF8 st) " Error\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"

def handle (w : World) (b : ByteArray) (r : Http.Req) (out : ByteArray) : World × ByteArray :=
  let w := { w with requests := w.requests + 1 }
  let pathIs (s : String) := r.pathEnd - r.pathStart == s.utf8ByteSize && sliceEq b r.pathStart s.toUTF8
  if pathIs "/api/v1/logger/health" then (w, out ++ respHealth)
  else if pathIs "/api/v1/logger/data" then (w, out ++ resp204)
  else if pathIs "/api/v1/logger/register" then
    (w, out ++ "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 34\r\n\r\n{\"key\":\"AAAAAAAAAAAAAAAAAAAAAA==\"}".toUTF8)
  else (w, out ++ resp404)

/-- Serve every complete request in `b[start, stop)`; returns bytes consumed and close flag. -/
def serveConn (w : World) (b : ByteArray) (start stop : Nat) (out : ByteArray) :
    (fuel : Nat) → World × ByteArray × Nat × Bool
  | 0 => (w, out, 0, false)
  | fuel+1 =>
    match Http.parse b start stop with
    | .wait => (w, out, 0, false)
    | .reject st => (w, out ++ respErr st, stop - start, true)
    | .req r =>
      let (w, out) := handle w b r out
      if r.close then (w, out, r.total, true) else
      let (w, out, n, cl) := serveConn w b (start + r.total) stop out fuel
      (w, out, r.total + n, cl)

@[export lg_batch]
def batch (w : World) (inp : ByteArray) (offs : ByteArray) (_now _ms : UInt64) :
    IO (World × BatchOut) := do
  let n := offs.size / 12
  let mut w := w
  let mut resp := ByteArray.emptyWithCapacity 4096
  let mut roffs := ByteArray.emptyWithCapacity (n * 16)
  for i in [0:n] do
    let fd := rd32 offs (12*i)
    let st := (rd32 offs (12*i+4)).toNat
    let len := (rd32 offs (12*i+8)).toNat
    let before := resp.size
    let (w', resp', used, cl) := serveConn w inp st (st + len) resp (len / 16 + 1)
    w := w'; resp := resp'
    roffs := push32 (push32 (push32 (push32 roffs fd) used.toUInt32) (resp.size - before).toUInt32)
      (if cl then 1 else 0)
  return (w, { resp, roffs, journal := .empty, catalog := .empty, pages := .empty, pidx := .empty,
               ctl := .empty })

@[extern "lg_run"]
opaque run (w : World) (dir : @& String) (port : UInt32) (seg lowSeg : UInt32) : IO Unit

end Ledger
