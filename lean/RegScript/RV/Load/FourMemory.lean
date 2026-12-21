import RegScript.RV.Load.FourParsed
import RegScript.RV.Load.Reuse

namespace RegScript.RVReadLiterals
open RV64 Zstd
open RVCopyLiterals (PlainAt)
open Jump (Kept)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def Four.memory (v : Four) (m : RAM) (lit src : Nat) :=
  let a := src+6
  let b := a+v.a.1.size
  let c := b+v.b.1.size
  let d := c+v.c.1.size
  let m := Jump.first.writes m lit a v.a.2
  let m := Jump.second.writes m lit b v.b.2
  let m := Jump.third.writes m lit c v.c.2
  fourthMemory m lit d v.d.1

/-- Stream initialization writes only the cursor array and the three
segment fields, even when a later marker fails. -/
def Outside (lit : Nat) (m after : RAM) :=
  ∀ p, p < lit+16 ∨ lit+92 ≤ p → after p = m p

theorem Outside.trans {lit : Nat} {m mid after : RAM}
    (first : Outside lit m mid) (second : Outside lit mid after) : Outside lit m after :=
  fun p hp => (second p hp).trans (first p hp)

theorem Jump.outside (i : Jump) (m : RAM) (lit ptr bits : Nat) :
    Outside lit m (i.writes m lit ptr bits) := by
  intro p hp
  have := i.field_bound
  unfold writes
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem fourth_outside (m : RAM) (lit ptr : Nat) (input : ByteArray) :
    Outside lit m (fourthMemory m lit ptr input) := by
  intro p hp
  unfold fourthMemory
  cases startBits input with
  | none => rfl
  | some bits =>
    rw [startMemory, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem Four.outside (v : Four) (m : RAM) (lit src : Nat) :
    Outside lit m (v.memory m lit src) :=
  (((Jump.first.outside _ _ _ _).trans (Jump.second.outside _ _ _ _)).trans
    (Jump.third.outside _ _ _ _)).trans (fourth_outside _ _ _ _)

structure FourArea (r : Registers) (f src : Nat) (input : ByteArray) : Prop where
  room : r 13+92 ≤ 2^64
  stack : r 13+92 ≤ f ∨ f+640 ≤ r 13
  source : src+input.size ≤ r 13 ∨ r 13+92 ≤ src
  fits : src+input.size < 2^64
  small : input.size ≤ 4000000
  frame : f+640 < 2^64
  sp : r 2 = f+640
  ret : ReturnAddress code.length (r 1)
  registers : ∀ i, r i < 2^64

/-- Each jump needs the same compressed span and the original stack
saves. Both facts are transferred through actual RAM writes. -/
structure Live (r : Registers) (initial : RAM) (f src : Nat) (input : ByteArray)
    (s : Registers) (m : RAM) : Prop where
  sp : s 2 = f
  fixedRegs : ∀ i, fixed i → s i = r i
  saved : ∀ p, f ≤ p → p < f+640 → m p = applyStores (Spill.saves r f spills) initial p
  data : PlainAt m src input 0 input.size

namespace Live

variable {r s t : Registers} {initial m after : RAM} {f src : Nat} {input : ByteArray}

theorem advance (live : Live r initial f src input s m) (area : FourArea r f src input)
    (kept : Kept s t) (away : Outside (r 13) m after) : Live r initial f src input t after := by
  refine ⟨(kept 2 (.inl rfl)).trans live.sp, fun i hi => (kept i (.inr hi)).trans
    (live.fixedRegs i hi), ?_, live.data.1, ?_⟩
  · intro p lo hi
    have := area.stack
    exact (away p (by omega)).trans (live.saved p lo hi)
  intro i hi
  have := area.source
  rw [away (src+i) (by omega)]
  exact live.data.2 i hi

theorem reject {run : Trace × RAM} {k : Nat} (live : Live r initial f src input s m)
    (area : FourArea r f src input) (enough : 15 ≤ k)
    (failed : Jump.Rejected s m k run) : Returned r 0 run.1 := by
  obtain ⟨j, u, time, step, kept⟩ := failed
  have endRun := drive_reject (s := u) (j-15) area.frame area.sp
    ((kept 2 (.inl rfl)).trans live.sp) area.ret area.registers
    (fun i hi => (kept i (.inr hi)).trans (live.fixedRegs i hi)) live.saved
  dsimp only at endRun
  rw [show j-15+15 = j by omega, ← step] at endRun
  exact endRun.1

end Live
end RegScript.RVReadLiterals
