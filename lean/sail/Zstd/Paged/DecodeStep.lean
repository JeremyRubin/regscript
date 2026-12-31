import Zstd.Paged.DecodeResume

/-! One complete iteration, parameterized by a proof of the nested
    call. Its effects include the visitor transcript, even on failure.
    All branches outside the two callees follow from the linked image. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev Effect := RAM → Nat → Nat → List Delivery → Prop

def NestedReturn (domain : Nat → Prop) (v w r : Registers) (a : RAM) (x : Nat)
    (effect : Effect) (s : Cpu) (ds : List Delivery) :=
  ∃ k t z pos, Preserved r t ∧ Frame v w a z ∧
    (t 10 ≠ 0 → Position w z (v 14) pos) ∧ effect z (t 10) pos ds ∧
    Link.AtPC text domain s k (resumePC x) t z

def Step (domain : Nat → Prop) (mode : Mode) (v w : Registers) (a : RAM)
    (data len count x bound : Nat) (effect : Effect) (s : Cpu) (ds : List Delivery) :=
  (¬Accepted x len count bound ∧ ds = [] ∧ Back domain mode v w a 0 s) ∨
  Accepted x len count bound ∧ ∃ z status pos,
    Frame v w a z ∧ (status ≠ 0 → Position w z (v 14) pos) ∧ effect z status pos ds ∧
      Continue domain mode v w a z data len count x status pos s

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {data len count pos visit arg : Nat} {effect : Effect}

theorem step (ctx : Context domain mode v w) (frame : Frame v w a z)
    (output : Position w z (v 14) pos) (loop : Loop w t data len count)
    (span : Span domain data len) (small : count ≤ 4000000)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+64) t z)
    (exec : let x := readLE z 3 data
      let bound := limit (v 14) pos
      ∀ {back k r}, Accepted x len count bound →
        Nested w r data len count x bound →
        Link.AtPC text domain back k (blockPC x) r (callRAM w z data x) →
        ThroughPages domain visit arg (NestedReturn domain v w r a x effect) back) :
    ThroughPages domain visit arg
      (Step domain mode v w a data len count (readLE z 3 data) (limit (v 14) pos) effect) s := by
  apply ThroughPages.memory (prepare ctx frame output loop span hit).memory
  rintro back (⟨invalid,failed⟩ | ⟨ok,k,r,nested,call⟩)
  · exact .done (.inl ⟨invalid,rfl,failed⟩)
  apply (exec ok nested call).map
  rintro result ds ⟨_,_,_,_,hold,kept,position,effects,ret⟩
  exact .inr ⟨ok,_,_,_,kept,position,effects,resume ctx kept span ok small nested hold position ret⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
