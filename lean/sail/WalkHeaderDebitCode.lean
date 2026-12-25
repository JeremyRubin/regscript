import WalkHeaderDecode
import WalkLoopFee

/-! The inline debit just after the directory header. Both counters
  are loaded with lw. A sign-extended high balance still covers any
  valid sum of bank and routine counts. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n : Nat}
  {hdr : Compute.Header} {xs : ReleaseDirectory.Wire} {program : List UInt8}
  {work next : Work}

def billing (op : Alu) (w : Registers) (remaining : Nat) :=
  put (put w 12 (op.signed 32 remaining)) 11 (op.plus (w 10) (w 18))

def paidRegs (op : Alu) (w : Registers) (spent : Nat) :=
  let t := put w 13 (op.signed 32 spent)
  let t := put t 12 (op.subWord (w 12) (w 11))
  put t 11 (op.plus (t 13) (w 11))

structure HeaderDebit (code : List Insn) (site : Nat) : Prop where
  check : ∀ op w, runSegment code op 3 (site-296) w =
    .read 4 (op.plus (w 8) 20) fun balance =>
      let t := billing op w balance
      if t 12 < t 11 then .tail (address (site+135)) t else .tail (address (site-293)) t
  update : ∀ op w, runSegment code op 7 (site-293) w =
    .read 4 (op.plus (w 8) 16) fun spent =>
      let t := paidRegs op w spent
      .write 4 (op.plus (w 8) 16) (op.low (t 11)) <|
      .write 4 (op.plus (w 8) 20) (op.low (t 12)) <|
      .write 4 (op.plus (w 20) 0) (op.low (w 18)) <|
      if w 10 = 0 then .tail (address (site-164)) t else .tail (address (site-286)) t

theorem billing.short (x : UInt32) (small : n ≤ 319) :
    rv.signed 32 x.toNat < n ↔ x.toNat < n := by
  change sx 32 x.toNat < n ↔ _
  unfold sx
  split <;> omega

theorem paidRegs.spent (x : UInt32) (small : n ≤ 319) :
    rv.low (rv.plus (rv.signed 32 x.toNat) n) = (x+n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  simp only [rv, add, sx, UInt32.toNat_add, cast]
  split <;> omega

theorem paidRegs.balance (x : UInt32) (enough : n ≤ x.toNat) :
    rv.low (rv.subWord (rv.signed 32 x.toNat) n) = (x-n.toUInt32).toNat := by
  have := x.toNat_lt
  have cast : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  have le : n.toUInt32 ≤ x := by rwa [UInt32.le_iff_toNat_le, cast]
  simp only [rv, subw, sx, UInt32.toNat_sub_of_le _ _ le, cast]
  split <;> split <;> omega

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
