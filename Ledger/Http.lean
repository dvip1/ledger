import Ledger.Bytes
/-! HTTP/1.1 request framing for a strict subset of RFC 9112.

Subset: request line `METHOD SP origin-form SP HTTP/1.x CRLF`; header lines `name: value CRLF`
(no obs-fold); at most one `Content-Length`; `Transfer-Encoding` is rejected (501); the head is at
most 8 KiB and the body at most 64 KiB. Out-of-subset input gets a 4xx/5xx and the connection is
closed. The parser works on a window `b[start, stop)` of a connection's buffered bytes. -/
namespace Ledger.Http

inductive Method | get | post | delete | other
  deriving DecidableEq, Repr

structure Req where
  method    : Method
  pathStart : Nat      -- target, e.g. "/api/v1/devices/xx/readings?from=1"
  pathEnd   : Nat      -- end of path (index of '?' or end of target)
  targetEnd : Nat
  bodyStart : Nat
  bodyLen   : Nat
  authStart : Nat      -- bearer token slice (authLen = 0 when absent)
  authLen   : Nat
  close     : Bool     -- `Connection: close` or HTTP/1.0
  total     : Nat      -- bytes of this request (head + body)
  deriving Repr

inductive Frame
  | req (r : Req)
  | reject (status : Nat)
  | wait
  deriving Repr

def maxHead : Nat := 8192
def maxBody : Nat := 65536

/-- Index of the first `\r\n\r\n` in `b[i, stop)`, scanning at most to `stop`. -/
def findHeadEnd (b : ByteArray) (i stop : Nat) : Option Nat :=
  if h : i + 3 < stop then
    if b.get! i == 13 && b.get! (i+1) == 10 && b.get! (i+2) == 13 && b.get! (i+3) == 10 then some i
    else findHeadEnd b (i+1) stop
  else none
termination_by stop - i

/-- Index of the first byte `c` in `b[i, stop)`, or `stop`. -/
def findByte (b : ByteArray) (c : UInt8) (i stop : Nat) : Nat :=
  if i < stop then (if b.get! i == c then i else findByte b c (i+1) stop) else stop
termination_by stop - i

/-- Skip spaces and tabs. -/
def skipWs (b : ByteArray) (i stop : Nat) : Nat :=
  if i < stop then (let c := b.get! i; if c == 32 || c == 9 then skipWs b (i+1) stop else i) else stop
termination_by stop - i

/-- Trim trailing spaces/tabs: the end of `b[i, j)` without OWS. -/
def trimEnd (b : ByteArray) (i j : Nat) : Nat :=
  if i < j then (let c := b.get! (j-1); if c == 32 || c == 9 then trimEnd b i (j-1) else j) else j
termination_by j - i

/-- Parse a decimal natural number of at most 9 digits from `b[i, j)`. -/
def parseDec (b : ByteArray) (i j : Nat) : Option Nat :=
  if i ≥ j || j - i > 9 then none else go i 0
where
  go (k acc : Nat) : Option Nat :=
    if k < j then
      let c := b.get! k
      if 48 ≤ c && c ≤ 57 then go (k+1) (acc * 10 + (c - 48).toNat) else none
    else some acc
  termination_by j - k

def isTchar (c : UInt8) : Bool :=
  (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90) || (48 ≤ c && c ≤ 57) ||
  c == 45 || c == 95 || c == 46 || c == 33 || c == 35 || c == 36 || c == 37 || c == 38 ||
  c == 39 || c == 42 || c == 43 || c == 94 || c == 96 || c == 124 || c == 126

def allTchar (b : ByteArray) (i j : Nat) : Bool :=
  if i < j then isTchar (b.get! i) && allTchar b (i+1) j else true
termination_by j - i

structure Hdrs where
  clen    : Option Nat := none
  dupLen  : Bool := false
  te      : Bool := false
  close   : Bool := false
  authS   : Nat := 0
  authL   : Nat := 0
  bad     : Bool := false

/-- Process header lines in `b[i, stop)`; `stop` is the index just past the CRLF of the last
    header line. `fuel` bounds the number of lines (each line has at least 2 bytes). -/
def headers (b : ByteArray) (i stop : Nat) (h : Hdrs) : (fuel : Nat) → Hdrs
  | 0 => if i < stop then { h with bad := true } else h
  | fuel+1 =>
    if i < stop then
      let eol := findByte b 13 i stop
      if eol + 1 ≥ stop || b.get! (eol+1) != 10 then { h with bad := true } else
      let colon := findByte b 58 i eol
      if colon == eol || colon == i || !allTchar b i colon then { h with bad := true } else
      let vs := skipWs b (colon+1) eol
      let ve := trimEnd b vs eol
      let nlen := colon - i
      let h :=
        if nlen == 14 && sliceEqCI b i "content-length".toUTF8 then
          match parseDec b vs ve with
          | some n => if h.clen.isSome then { h with dupLen := true } else { h with clen := some n }
          | none => { h with bad := true }
        else if nlen == 17 && sliceEqCI b i "transfer-encoding".toUTF8 then { h with te := true }
        else if nlen == 10 && sliceEqCI b i "connection".toUTF8 then
          (if ve - vs == 5 && sliceEqCI b vs "close".toUTF8 then { h with close := true } else h)
        else if nlen == 13 && sliceEqCI b i "authorization".toUTF8 then
          (if ve - vs > 7 && sliceEqCI b vs "bearer ".toUTF8 then
             let ts := skipWs b (vs + 7) ve
             { h with authS := ts, authL := ve - ts }
           else h)
        else h
      headers b (eol + 2) stop h fuel
    else h

def methodOf (b : ByteArray) (i j : Nat) : Method :=
  if j - i == 3 && sliceEq b i "GET".toUTF8 then .get
  else if j - i == 4 && sliceEq b i "POST".toUTF8 then .post
  else if j - i == 6 && sliceEq b i "DELETE".toUTF8 then .delete
  else .other

/-- Frame one request starting at `start`, with buffered bytes up to `stop`. -/
def parse (b : ByteArray) (start stop : Nat) : Frame :=
  let lim := min stop (start + maxHead)
  match findHeadEnd b start lim with
  | none => if stop - start ≥ maxHead then .reject 431 else .wait
  | some he =>
    -- request line
    let eol := findByte b 13 start he
    let sp1 := findByte b 32 start eol
    if sp1 == eol || sp1 == start then .reject 400 else
    let sp2 := findByte b 32 (sp1+1) eol
    if sp2 == eol || b.get! (sp1+1) != 47 then .reject 400 else
    if eol - sp2 != 9 || !sliceEq b (sp2+1) "HTTP/1.".toUTF8 then .reject 400 else
    let minor := b.get! (sp2+8)
    if minor != 49 && minor != 48 then .reject 505 else
    let h := headers b (eol+2) (he+2) {} (he + 2 - start)
    if h.bad || h.dupLen then .reject 400 else
    if h.te then .reject 501 else
    let blen := h.clen.getD 0
    if blen > maxBody then .reject 413 else
    let bodyStart := he + 4
    if bodyStart + blen > stop then .wait else
    .req {
      method := methodOf b start sp1
      pathStart := sp1 + 1
      pathEnd := findByte b 63 (sp1+1) sp2
      targetEnd := sp2
      bodyStart, bodyLen := blen
      authStart := h.authS, authLen := h.authL
      close := h.close || minor == 48
      total := bodyStart + blen - start }

end Ledger.Http
