/-! Static dashboard assets, embedded in the binary at build time. `web/proofs.txt` is written by
`tools/check_proofs.sh` from the Lean environment (theorem names and the axioms each depends on). -/
namespace Ledger.Web
def indexHtml : ByteArray := (include_str "../web/index.html").toUTF8
def proofsTxt : ByteArray := (include_str "../web/proofs.txt").toUTF8
end Ledger.Web
-- assets: 70583cbf8cd56a32
