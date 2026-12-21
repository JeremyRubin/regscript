import RegScript.RV.Match.Observe
import RegScript.RV.Match.Pages

namespace RegScript.RVPagedMatch
open RV64 Zstd

/-- Each completed fragment requires a bounded sequence of host copies,
then an optional observation of the page it completed. Resume after each
host call on the RAM and registers returned by that call. At the end
check the actual caller transfer on the final RAM. -/
def Pieces (h : Prefix) (f out base start last visitor ctx dist : Nat)
    (watch : Nat → Prop) (finish : Trace → RAM → Prop) : Nat → RAM → List Nat → Trace × RAM → Prop
  | _, _, [], run => finish run.1 run.2
  | pos, bytes, n :: ns, run =>
    let written := ZstdCopy.copy bytes pos dist n
    Copies base (min h.size 131072) 105
      (VisitThen h f out base start last visitor ctx pos n watch written
        (Pieces h f out base start last visitor ctx dist watch finish (pos+n) written ns))
      12 run.1 run.2

end RegScript.RVPagedMatch
