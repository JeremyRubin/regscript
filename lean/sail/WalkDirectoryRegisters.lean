import WalkDirectoryCode

/-! Track the descriptor loop's callee-saved registers separately
  from its index and table temporaries. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t u r : Registers} {site start fuel slot d p addr origin : Nat}
  {m a z : RAM} {wire : List UInt8} {s : Cpu}
  {dir : ReleaseControl.Directory} {bytes text : List Nat}
  {i j n position : Nat} {peak : RoutineDepth.Frames} {body : Nat × List UInt8}
  {rows : List (Nat × List UInt8)} {defs : List ReleaseControl.Routine}

def Steady (r w : Registers) : Prop :=
  ∀ i, i ≠ 1 → volatile i = false → i ≠ 9 → i ≠ 18 → i ≠ 19 → i ≠ 21 → i ≠ 22 → w i = r i

theorem Steady.after (held : Steady r w) (saved : Restores w t) : Steady r t :=
  fun i ne quiet h j k l f => (saved i ne quiet).trans (held i ne quiet h j k l f)

theorem Steady.write (held : Steady r w) (n value : Nat)
    (free : volatile n = true ∨ n = 9 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 22) :
    Steady r (put w n value) := by
  intro i ne quiet h j k l f
  have apart : i ≠ n := by
    rintro rfl
    rw [quiet] at free
    simp [h,j,k,l,f] at free
  rw [put, if_neg apart]
  exact held i ne quiet h j k l f

structure TableArgs (domain : Nat → Prop) (v r : Registers) : Prop extends CallerRegs v r where
  stack : Stack domain v
  base : r 20+832 = v 12

structure Indexed (v r w : Registers) (i : Nat) : Prop where
  saved : Steady r w
  table : w 9 = v 2+24
  index : w 18 = i
  one : w 19 = 1
  more : w 21 = 3

theorem Indexed.after (state : Indexed v r w i) (abi : Restores w t) : Indexed v r t i :=
  ⟨state.saved.after abi, (abi 9 (by decide) rfl).trans state.table,
    (abi 18 (by decide) rfl).trans state.index, (abi 19 (by decide) rfl).trans state.one,
    (abi 21 (by decide) rfl).trans state.more⟩

theorem Indexed.preserve (state : Indexed v r w i) (abi : Preserved w t) : Indexed v r t i :=
  state.after fun j _ quiet => abi j quiet

theorem Indexed.setSlot (state : Indexed v r w i) (value : Nat) : Indexed v r (put w 22 value) i :=
  ⟨state.saved.write _ _ (by decide), state.table, state.index, state.one, state.more⟩

theorem Steady.caller (held : Steady r w) (args : TableArgs domain v r)
    (entry : Ready s w (ptr site)) : CallerRegs v w := by
  refine ⟨?_, (held 2 (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans args.sp,
    (held 8 (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans args.machine, args.state⟩
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨word, eq, _⟩ := entry.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  rw [held i (by omega) quiet (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact args.fits i

theorem Steady.base (held : Steady r w) (args : TableArgs domain v r) :
    w 20+832 = v 12 := by
  rw [held 20 (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact args.base

theorem Indexed.routine (state : Indexed v r w i) (args : TableArgs domain v r)
    (hit : Link.AtPC text domain s fuel site w m) (dest : w 22 = row v i)
    (fields : Region domain v 8 (row v i+16)) : RoutineArgs domain v w (row v i) := by
  obtain ⟨_, _, ready, _⟩ := hit
  exact ⟨state.saved.caller args ready, ⟨args.stack, fields, state.saved.base args, dest⟩,
    state.one, state.more⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
