import WalkHeaderOutcome

/-! The declared-bank loop keeps the length and frame base live
  alongside a descending count and an ascending bank pointer. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

def BankSaved (w t : Registers) :=
  ∀ k, volatile k = false → k ∉ [1,18,19,21,22,23,24,25,26,27] → t k = w k

theorem BankSaved.ofRestores (same : Restores w t) : BankSaved w t :=
  fun k quiet free => same k (by intro eq; subst k; exact free (by decide)) quiet

theorem BankSaved.trans (a : BankSaved w t) (b : BankSaved t u) : BankSaved w u :=
  fun k quiet free => (b k quiet free).trans (a k quiet free)

theorem BankSaved.frame (same : BankSaved w t) (before : DequeFrame domain v w caller pc m) :
    DequeFrame domain v t caller pc m := by
  refine ⟨(same 2 rfl (by decide)).trans before.sp, before.top, before.room, before.link,
    ?_, before.saved⟩
  intro k quiet sp free
  exact (same k quiet (by simp [dequeSlots] at free; simp; omega)).trans
    (before.fixed k quiet sp free)

theorem BankSaved.args (same : BankSaved w t) (before : TableArgs domain v w)
    (hit : Link.AtPC text domain s fuel pc t a) : TableArgs domain v t := by
  refine ⟨⟨?_, (same 2 rfl (by decide)).trans before.sp,
    (same 8 rfl (by decide)).trans before.machine, before.state⟩, before.stack, ?_⟩
  · intro k
    by_cases physical : 0 < k ∧ k < 32
    · obtain ⟨_, _, entry, _⟩ := hit
      obtain ⟨word, eq, _⟩ := entry.gprs ⟨k-1, by omega⟩
      change word.toNat = t (k-1+1) at eq
      rw [Nat.sub_add_cancel physical.1] at eq
      rw [← eq]
      exact word.isLt
    rw [same k (by simp [volatile]; omega) (by simp; omega)]
    exact before.fits k
  rw [same 20 rfl (by decide)]
  exact before.base

structure BankRegs (v w : Registers) (i left : Nat) : Prop where
  index : w 18 = i
  remaining : w 21 = left
  cursorBase : w 22 = v 2+9776
  slot : w 23 = v 2+8196+24 * i
  limit : w 24 = 255
  array : w 25 = 2047
  range : w 26 = 2^64-1040
  arena : w 27 = 520000

theorem BankRegs.after (regs : BankRegs v w i left) (keep : Restores w t) :
    BankRegs v t i left :=
  ⟨(keep 18 (by decide) rfl).trans regs.index, (keep 21 (by decide) rfl).trans regs.remaining,
    (keep 22 (by decide) rfl).trans regs.cursorBase, (keep 23 (by decide) rfl).trans regs.slot,
    (keep 24 (by decide) rfl).trans regs.limit, (keep 25 (by decide) rfl).trans regs.array,
    (keep 26 (by decide) rfl).trans regs.range, (keep 27 (by decide) rfl).trans regs.arena⟩

def bankSetup (op : Alu) (w : Registers) :=
  let t := put (put w 18 (op.plus 0 0)) 11 520192
  let t := put (put t 12 8192) 12 (op.plus 8192 1584)
  let t := put t 22 (op.plus (w 2) (op.plus 8192 1584))
  let t := put t 10 (op.left (w 10) 32)
  let t := put t 12 8192
  let t := put (put t 12 (op.plus 8192 4)) 23 (op.plus (w 2) (op.plus 8192 4))
  let t := put (put t 24 (op.plus 0 255)) 25 (op.plus 0 2047)
  let t := put (put t 26 (op.plus 0 (2^64-1040))) 27 (op.plus 520192 (2^64-192))
  put t 21 (op.right (op.left (w 10) 32) 32)

structure BankSetup (code : List Insn) (site : Nat) : Prop where
  start : ∀ op w, runSegment code op 17 (site-286) w =
    (.write 4 (op.plus (w 20) (2^64-4)) (op.low (w 10)) <|
    .write 4 (op.plus (w 20) 4) (op.low 0) <|
    .tail (address (site-261)) (bankSetup op w))

def bankStartRAM (v : Registers) (m : RAM) (count : Nat) :=
  storeLE (storeLE m 4 (v 2+9724) count) 4 (v 2+9732) 0

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
