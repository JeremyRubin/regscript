import SourceBankLoop

/-! For mode seven the linked code reverses the index twice.
  The first reversal uses ADDW, the second a full-width addition. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
  {ord : Option Nat} {bank : ReleaseMachine.Bank} {st : ReleaseMachine.State}
variable {banks : List ReleaseMachine.Bank} {b : ReleaseDirectory.Bank}
  {row i : Nat}

private theorem checkAge (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+133) w m)
    (fields : Descriptor true v w pool row) (n : w 14 = count) (k : w 10 = age)
    (live : age < count) : AgeAt text domain s v m pool row source count age true := by
  have step := code.age rv w
  rw [n, k, if_neg (by omega)] at step
  exact ⟨_, _, fields, n, k, hit.then_tail image (by decide) step⟩

private theorem reverseStep (code : BankCode (loadLinked text 0) source)
    (op : Alu) (w : Registers) :
    runSegment (loadLinked text 0) op 2 (source+131) w =
      .tail (address (source+133)) (put (put w 10 (op.xor (w 10) (2^64-1))) 10
        (op.addWord (w 14) (op.xor (w 10) (2^64-1)))) :=
  code.reverse op w

theorem BankCode.loopSlot (code : BankCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : OrdinalAt text domain s v m pool row source count i mode)
    (memory : Banks domain m v pool lengths arena banks) (small : count ≤ 520000)
    (live : i < count) (kind : mode = 6 ∨ mode = 7) :
    ReadySlot text domain s v m source row arena lengths (position mode count i) := by
  obtain ⟨_, w, fields, index, n, modeEq, entry⟩ := hit
  let t := put w 16 (rv.plus 0 6)
  have kept : Descriptor true v t pool row :=
    ⟨fields.saved.trans (.put_reg _ _ _ rfl), fields.base, fields.dest, fields.descriptor⟩
  have step := code.direction rv w
  dsimp only at step
  change _ = if w 15 = 6 then _ else _ at step
  rw [modeEq] at step
  rcases kind with rfl | rfl
  · rw [if_pos rfl] at step
    have start := entry.then_tail image (by decide) step
    have ready := checkAge code image start kept n index live
    rw [position, if_neg (by decide)]
    exact code.toSlot image ready memory small live
  rw [if_neg (by decide)] at step
  have start := entry.then_tail image (by decide) step
  have rev := reverseStep code rv t
  rw [show t 10 = i from index, show t 14 = count from n, newestWord small live] at rev
  have after := start.then_tail image (by decide) rev
  have bound : count - 1 - i < count := by omega
  have ready := checkAge (age := count - 1 - i) code image after
    (show Descriptor true v _ pool row from
      ⟨(kept.saved.trans (.put_reg _ 10 _ rfl)).trans (.put_reg _ 10 _ rfl),
        fields.base, fields.dest, fields.descriptor⟩) n rfl bound
  have result := code.toSlot image ready memory small bound
  rw [show count - 1 - (count - 1 - i) = i by omega] at result
  rw [position, if_pos rfl]
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
