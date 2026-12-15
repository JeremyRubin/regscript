import RegScript.NanoExecMeter
import RegScript.NanoRecordLayout
import RegScript.NanoWiring

namespace RegScript.NanoBase.WalkMeter
open ExecMeter

def zero : Counters := ⟨0,0,0,0⟩
def lanes (i : Fin 128) : Source 128 := .pin i

def body (old : Layout 128 m) (work : Layout Width m) (cost : Counters) : Body m :=
  ((work.link (Product.constant (initial zero cost))).seq
    (old.load (work.inside counter) lanes (List.finRange 128))).seq
    ((work.link ExecMeter.body).seq ((work.inside counter).load old lanes (List.finRange 128)))

end RegScript.NanoBase.WalkMeter
