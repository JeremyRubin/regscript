import WalkEffectSchnorr

/-! Execution of 0x54 requires both physical operands. After these two
reads, the real reader will no longer be passed to the policy operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.ShortSignature

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {bs : Bytes} {x y : UInt8}

theorem bytes (code : Effect.Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+183) w m)
    (frame : Frame domain v pc w m) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (x::y::bs)) (rd : w 12 = v 12)
    (machine : w 19 = v 10) (execute : w 8 = 0) :
    ∃ n t a, Link.AtPC text domain s n (start+194) t a ∧
      Frame domain v pc t a ∧ t 19 = v 10 ∧ t 10 = 1 ∧
      readLE a 1 (t 2+8) = x.toNat ∧ readLE a 1 (t 2+55) = y.toNat ∧
      OperandReader (v 12) p len a bs ∧ Outside v a m := by
  obtain ⟨u, _, live, status, back, rest, flag, ptr, saved⟩ :=
    code.firstByte leaf hit frame h input rd
  have first := code.test u
  rw [if_neg (show u 10 ≠ 0 by have : u 10 = 1 := status; omega)] at first
  have next := back.then_tail leaf.toImage (by decide) first
  obtain ⟨t, _, kept, one, last, data, mode, ptr'⟩ :=
    code.secondByte leaf next live h rest saved
  have second := code.mode t
  rw [mode, flag, execute, if_neg (by simp)] at second
  refine ⟨_, _, _, last.then_tail leaf.toImage (by decide) second, kept,
    ptr'.trans (ptr.trans machine), one, ?_, ?_, data, ?_⟩
  · have := h.top
    have := h.room
    have := h.reader
    rw [kept.sp]
    refine (read_same _ _ ?_).trans
      (localByte.value (v := v) (len := len) (m := m) (bs := y::bs) (pos := 8))
    intro i lo hi
    exact localByte.outside (pos := 55) (bs := y::bs) i (by omega) (by omega)
  · rw [kept.sp]; exact localByte.value
  exact Outside.local (Outside.local (fun _ _ _ => rfl) h (by decide)) h (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.ShortSignature
