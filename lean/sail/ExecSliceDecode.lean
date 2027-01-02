import ExecSliceDecodeProgram
import ExecSliceDecodeScalar
import ExecSliceDecodeShort

/-! After a successful rs_take, the raw bytes completely determine
  the packed slice fields. Width and source bounds are checked later. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b c d : UInt8} {f : Fields} {indexed : Bool}

theorem DecodeCode.run {form : Form} {raw : ReleaseSliceFields.Bytes}
    (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+afterTake form) w m)
    (active : Tracked domain v w pc m) (status : w 10 = 1) (kind : w 19 = formCode form)
    (borrow : Borrowed domain (base v) ptr (size form) m raw)
    (decoded : ReleaseSliceFields.decode form raw = some f) :
    ∃ n t, Tracked domain v t pc m ∧ Decoded t f ∧ Link.AtPC text domain s n (slice+142) t m := by
  cases form with
  | short =>
    rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> try contradiction
    exact code.shortRun image hit active status kind borrow decoded
  | scalar =>
    rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try contradiction
    exact code.scalarRun image hit active status kind borrow decoded
  | program indexed =>
    rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> try contradiction
    exact code.programRun image hit active status kind borrow decoded

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
