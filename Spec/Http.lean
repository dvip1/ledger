/-! # Spec: the HTTP/1.1 subset Ledger accepts (RFC 9112, narrowed)

* request line `METHOD SP origin-form SP "HTTP/1." ("0"/"1") CRLF`
* header lines `token ":" OWS value OWS CRLF`; no obs-fold
* at most one `Content-Length` (decimal, ≤ 9 digits); `Transfer-Encoding` → 501
* head ≤ 8 KiB (else 431); body ≤ 64 KiB (else 413)
* `Connection: close` or HTTP/1.0 closes after the response

Anything outside the subset is answered with a 4xx/5xx and the connection is closed. The judge
(Go `net/http`) and browsers stay inside it. Framing is implemented in `Ledger/Http.lean`; a
theorem relating the two (H1 in the design) is not yet proved — see PROGRESS.md. -/
namespace Spec.Http
def maxHead : Nat := 8192
def maxBody : Nat := 65536
end Spec.Http
