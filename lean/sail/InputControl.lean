import InputCallback
import InputAuthLeafLinked
import InputAuthReject

/-! Invalid controls return false at the external boundary. For a
  declared leaf, retain the bytes that the host will authenticate. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r : Registers}
  {base p wire len fuel slots width addr : Nat} {ticks : UInt32}
  {program : List UInt8} {bytes : List Nat}

theorem PooledStack.badControl (h : PooledStack domain base r m)
    (hit : Link.AtPC text domain s fuel (inputBase+110) w m)
    (fixed : Fixed base (args r) w)
    (bad : ¬ (w 14 ≤ 4097 ∧ w 14 % 32 = 1) ∨
      (Mapped domain 1 (w 6) ∧ readLE m 1 (w 6) ≠ 0xdb ∧ w 15 ≠ 0)) :
    Rejected domain s r := by
  have exit : ControlRejected text domain s base inputBase (args r) m := by
    by_cases valid : w 14 ≤ 4097 ∧ w 14 % 32 = 1
    · obtain ⟨mapped, tag, pool⟩ := bad.resolve_left (fun fail => fail valid)
      exact input_auth_leaf.badTag input_auth input_debit verifier_image hit fixed
        valid.1 valid.2 mapped tag pool
    exact input_auth_leaf.badLength verifier_image hit fixed valid
  obtain ⟨_, _, reached, live, zero⟩ := exit
  exact h.rejected (input_return.run verifier_image reached h.input live (ok := false) zero)

structure AuthSpan (domain : Nat → Prop) (base ptr len : Nat) (data : List UInt8)
    (m : RAM) : Prop where
  length : len = data.length
  mapped : Mapped domain len ptr
  endPtr : ptr+len ≤ 2^64
  apart : ptr+len ≤ base ∨ base+496 ≤ ptr
  bytes : ∀ i b, data[i]? = some b → readLE m 1 (ptr + i) = b.toNat

theorem AuthSpan.keep (span : AuthSpan domain base p len program m)
    (writes : FrameWrites base a m) : AuthSpan domain base p len program a := by
  refine { span with bytes := ?_ }
  intro i b eq
  have := span.apart
  have := span.length
  have : i < program.length := List.getElem?_eq_some_iff.mp eq |>.choose
  exact (read_same _ _ fun k lo hi => writes k (by omega)).trans (span.bytes i b eq)

theorem AuthSpan.declared (span : AuthSpan domain base p len program m)
    (head : program.head? = some 0xdb) :
    Mapped domain 1 p ∧ readLE m 1 p = 0xdb := by
  have eq : program[0]? = some 0xdb := by cases program <;> exact head
  have := span.length
  have : 0 < program.length := List.getElem?_eq_some_iff.mp eq |>.choose
  exact ⟨fun k lo hi => span.mapped k lo (by omega), span.bytes 0 _ eq⟩

theorem Layout.programSpan (h : Layout domain base p wire slots width program addr bytes m) :
    AuthSpan domain base wire program.length program m := by
  have gap := h.wireSafe
  unfold OutsideInput at gap
  exact ⟨rfl, h.mapped, Nat.le_of_lt h.endPtr, by omega, h.byte⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
