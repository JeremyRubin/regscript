import ExecSegmentChargeCode

/-! The selector count is rounded with SRLIW, the output count with
  SRLI. Both charges subtract a word from a sign-extended balance.
  Even a zero charge writes both receipt words back to memory. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WalkBatch CSource.Charge

variable {form : Form} {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel n : Nat} {work : Work}

theorem Frame.answer {ok : Bool} (frame : Frame form domain v w pc m)
    (layout : Layout (loadLinked text 0) start form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+form.ret) w m) (bit : w 10 = ok.toNat) :
    PolicyOp.Answer text domain s v pc m ok := by
  obtain ⟨t, held, result, out⟩ := frame.finish layout image hit
  exact ⟨_, t, held, result.trans bit, out⟩

theorem Frame.abort (frame : Frame form domain v w pc m)
    (layout : Layout (loadLinked text 0) start form) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+form.fail) w m) :
    PolicyOp.Answer text domain s v pc m false :=
  (frame.put 10 _ (.inl rfl)).answer layout image
    (hit.then_tail image (by decide) (layout.fail rv w)) rfl

theorem entryPrice (small : n ≤ 64) :
    rv.shift (rv.plus n 7) 3 = VM.units n := by
  simp only [rv, srlw, add, sx, Nat.shiftRight_eq_div_pow, show 3 % 32 = 3 by decide, VM.units]
  split <;> omega

theorem exitPrice (small : n ≤ 64) : rv.right (rv.plus n 7) 3 = VM.units n := by
  simp only [rv, add, Nat.shiftRight_eq_div_pow, VM.units]
  omega

theorem canPay (x : UInt32) (small : n ≤ 64) :
    rv.signed 32 x.toNat ≥ VM.units n ↔ VM.units n ≤ x.toNat := by
  simp only [rv, sx, VM.units]
  split <;> omega

theorem unsigned (x : UInt32) :
    rv.right (rv.left (rv.signed 32 x.toNat) 32) 32 = x.toNat := by
  have := x.toNat_lt
  simp only [rv, sx, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem debitWord (x : UInt32) (funded : n ≤ x.toNat) :
    rv.subWord (rv.signed 32 x.toNat) n = rv.signed 32 (x-n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have le : n.toUInt32 ≤ x := by rwa [UInt32.le_iff_toNat_le, cast]
  change sx 32 ((sx 32 x.toNat + 2^64 - n) % 2^32) = sx 32 _
  rw [UInt32.toNat_sub_of_le _ _ le, cast]
  congr 1
  unfold sx
  split <;> omega

theorem debit.fields (w : Registers) (left : w 10 = rv.signed 32 work.remaining.toNat)
    (price : w 11 = n) (funded : n ≤ work.remaining.toNat) :
    rv.low (debit rv w work.spent.toNat 11) = (bodyCost work n).spent.toNat ∧
    rv.low (debit rv w work.spent.toNat 10) = (bodyCost work n).remaining.toNat ∧
    debit rv w work.spent.toNat 10 = rv.signed 32 (bodyCost work n).remaining.toNat := by
  have fields (op : Alu) : debit op w work.spent.toNat 11 =
      op.plus (op.signed 32 work.spent.toNat) (w 11) ∧
      debit op w work.spent.toNat 10 = op.subWord (w 10) (w 11) := ⟨rfl, rfl⟩
  rw [(fields rv).1, (fields rv).2, left, price, debitWord work.remaining funded]
  refine ⟨PolicyOp.addPrice _ (Nat.lt_of_le_of_lt funded work.remaining.toNat_lt), ?_, rfl⟩
  have := (work.remaining-n.toUInt32).toNat_lt
  simp only [rv, sx, bodyCost]
  split <;> omega

theorem settle.fields (w : Registers) (left : w 10 = rv.signed 32 work.remaining.toNat)
    (price : w 12 = n) (funded : n ≤ work.remaining.toNat) :
    rv.low (settle rv w work.spent.toNat 11) = (bodyCost work n).spent.toNat ∧
    rv.low (settle rv w work.spent.toNat 10) = (bodyCost work n).remaining.toNat ∧
    settle rv w work.spent.toNat 10 = rv.signed 32 (bodyCost work n).remaining.toNat := by
  exact debit.fields (put w 11 (w 12)) left price funded

theorem Frame.charged (frame : Frame form domain v w pc m)
    (above : v 2 ≤ v 10) (fee : Work) : Frame form domain v w pc (receipt v m fee) := by
  apply frame.keep (.refl _)
  intro k lo hi
  unfold receipt
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

private theorem storeBack (m : RAM) (len p : Nat) : storeLE m len p (readLE m len p) = m := by
  induction len generalizing p with
  | zero => rfl
  | succ len ih =>
    have := (m p).toNat_lt
    funext i
    simp only [readLE, storeLE]
    split
    · subst i
      apply UInt8.toNat_inj.mp
      change ((m p).toNat + 256 * readLE m len (p+1)) % 256 = (m p).toNat
      omega
    rw [show ((m p).toNat + 256 * readLE m len (p+1)) / 256 = readLE m len (p+1) by omega, ih]

theorem freeReceipt (data : PolicyOp.VerifyMachine domain v m work) :
    receipt v m (bodyCost work 0) = m := by
  have unchanged : bodyCost work 0 = work := by
    simp [bodyCost, show Nat.toUInt32 0 = 0 from rfl]
  rw [unchanged, receipt, ← data.spent, ← data.left, storeBack, storeBack]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
