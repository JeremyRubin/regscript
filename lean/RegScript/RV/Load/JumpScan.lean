import RegScript.RV.Load.JumpRead
import RegScript.RV.Load.Marker

namespace RegScript.RVReadLiterals.Jump
open RV64

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

def nextPC : Jump → Nat
  | first => 427 | second => 678 | third => 726

def storePC : Jump → Nat
  | first => 425 | second => 676 | third => 724

def markerReg : Jump → Nat
  | first | second => 5
  | third => 17

def bitsReg : Jump → Nat
  | first => 15 | second => 17 | third => 16

def litReg : Jump → Nat
  | first => 13 | second | third => 12

/-- The third stream leaves the subtraction for the tail initializer.
At that point the length register includes the third stream. -/
def Next (i : Jump) (s : Registers) (lit src ptr n left : Nat) : Prop :=
  match i with
  | first => s 13 = lit ∧ s 14 = src ∧ s 16 = ptr ∧ s 12 = n ∧ s 17 = left-n
  | second => s 12 = lit ∧ s 14 = src ∧ s 16 = ptr ∧ s 15 = n ∧ s 13 = left-n
  | third => s 12 = lit ∧ s 15 = ptr ∧ s 14 = n ∧ s 13 = left

def Kept (s t : Registers) := ∀ j, j = 2 ∨ fixed j → t j = s j

theorem Kept.trans {s t u : Registers} (h : Kept s t) (g : Kept t u) : Kept s u :=
  fun j hj => (g j hj).trans (h j hj)

theorem kept_checked (i : Jump) (s : Registers) (y x n : Nat) :
    Kept s (i.checked rv s y x n) := by
  intro j hj
  unfold fixed at hj
  cases i <;> simp only [checked, put] <;> repeat' first | rfl | split <;> try omega

theorem kept_probed (i : Jump) (s : Registers) (ptr off addr x : Nat) :
    Kept s (i.probed s ptr off addr x) := by
  intro j hj
  unfold fixed at hj
  cases i <;> simp only [probed, put] <;> repeat' first | rfl | split <;> try omega

private theorem kept_ready (i : Jump) (s : Registers) (z left bits : Nat) :
    Kept s (i.ready rv s z left bits) := by
  intro j hj
  unfold fixed at hj
  cases i <;> simp only [ready, put] <;> repeat' first | rfl | split <;> try omega

private theorem store_step (i : Jump) (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) i.storePC s =
      let bits := a.plus (s i.markerReg) (s i.bitsReg)
      .write 4 (a.plus (s i.litReg) (i.field+8)) (a.low bits)
        (execute a code k i.nextPC (put s i.bitsReg bits)) := by
  cases i <;> rfl

def beforeScan (i : Jump) (s : Registers) (y x ptr n left z : Nat) :=
  let u := i.checked rv s y x n
  let t := i.probed u ptr (n-1) (ptr+(n-1)) z
  i.ready rv t z (left-n) (8*(n-1))

private theorem scan (i : Jump) {s : Registers} (k y x ptr n z left lit src : Nat)
    (record : i.record s = lit) (base : s 14 = src) (size : i.available rv s = left)
    (pos : 0 < z) (byte : z < 256) (room : lit+92 ≤ 2^64) :
    let u := i.beforeScan s y x ptr n left z
    ∃ j t, k ≤ j ∧ execute rv code (k+29) i.branch u = execute rv code j i.storePC t ∧
      t i.markerReg = z.log2 ∧ t i.bitsReg = 8*(n-1) ∧ t i.litReg = lit ∧
      ∀ bits, let w := put t i.bitsReg bits
        Kept s w ∧ w 10 = s 10 ∧ w 11 = s 11 ∧ i.Next w lit src ptr n left := by
  intro u
  have keep : Kept s u := ((i.kept_checked s y x n).trans (i.kept_probed _ _ _ _ _)).trans
    (i.kept_ready _ _ _ _)
  have move : rv.plus lit 0 = lit := Nat.mod_eq_of_lt (by omega)
  cases i
  · obtain ⟨j, t, time, step, value, same⟩ :=
      first_marker.scan (s := u) (x := z) k rfl rfl pos byte
    refine ⟨j, t, time, step, value, same 15 (by decide) (by decide) (by decide),
      (same 13 (by decide) (by decide) (by decide)).trans record, ?_⟩
    intro bits w
    refine ⟨?_, same 10 (by decide) (by decide) (by decide),
      same 11 (by decide) (by decide) (by decide), ?_⟩
    · intro i hi
      unfold fixed at hi
      exact (if_neg (by omega : i ≠ 15)).trans ((same i (by omega) (by omega) (by omega)).trans (keep i hi))
    exact ⟨(same 13 (by decide) (by decide) (by decide)).trans record,
      (same 14 (by decide) (by decide) (by decide)).trans base,
      same 16 (by decide) (by decide) (by decide), same 12 (by decide) (by decide) (by decide),
      same 17 (by decide) (by decide) (by decide)⟩
  · obtain ⟨j, t, time, step, value, same⟩ :=
      second_marker.scan (s := u) (x := z) k rfl rfl pos byte
    have relocated : t 12 = lit := by
      rw [same 12 (by decide) (by decide) (by decide)]
      change rv.plus (Jump.second.record s) 0 = lit
      rw [record, move]
    refine ⟨j, t, time, step, value, same 17 (by decide) (by decide) (by decide), relocated, ?_⟩
    intro bits w
    refine ⟨?_, same 10 (by decide) (by decide) (by decide),
      same 11 (by decide) (by decide) (by decide), ?_⟩
    · intro i hi
      unfold fixed at hi
      exact (if_neg (by omega : i ≠ 17)).trans ((same i (by omega) (by omega) (by omega)).trans (keep i hi))
    exact ⟨relocated, (same 14 (by decide) (by decide) (by decide)).trans base,
      same 16 (by decide) (by decide) (by decide), same 15 (by decide) (by decide) (by decide),
      same 13 (by decide) (by decide) (by decide)⟩
  · obtain ⟨j, t, time, step, value, same⟩ :=
      third_marker.scan (s := u) (x := z) k rfl rfl pos byte
    refine ⟨j, t, time, step, value, same 16 (by decide) (by decide) (by decide),
      (same 12 (by decide) (by decide) (by decide)).trans record, ?_⟩
    intro bits w
    refine ⟨?_, same 10 (by decide) (by decide) (by decide),
      same 11 (by decide) (by decide) (by decide), ?_⟩
    · intro i hi
      unfold fixed at hi
      exact (if_neg (by omega : i ≠ 16)).trans ((same i (by omega) (by omega) (by omega)).trans (keep i hi))
    exact ⟨(same 12 (by decide) (by decide) (by decide)).trans record,
      same 15 (by decide) (by decide) (by decide), same 14 (by decide) (by decide) (by decide),
      (same 13 (by decide) (by decide) (by decide)).trans size⟩

theorem field_bound (i : Jump) : 16 ≤ i.field ∧ i.field ≤ 48 := by cases i <;> decide

theorem drive_scan (i : Jump) {s : Registers} (k : Nat) (m : RAM) (y x ptr n z left lit src : Nat)
    (record : i.record s = lit) (base : s 14 = src) (size : i.available rv s = left)
    (pos : 0 < z) (byte : z < 256) (room : lit+92 ≤ 2^64) (small : n ≤ 4000000) :
    let bits := 8*(n-1)+z.log2
    let u := i.beforeScan s y x ptr n left z
    ∃ j w, k ≤ j ∧ (execute rv code (k+31) i.branch u).drive m =
      (execute rv code j i.nextPC w).drive (storeLE m 4 (lit+(i.field+8)) bits) ∧
      Kept s w ∧ w 10 = s 10 ∧ w 11 = s 11 ∧ i.Next w lit src ptr n left := by
  intro bits u
  obtain ⟨j, t, budget, step, top, length, atLit, next⟩ :=
    i.scan (k+2) y x ptr n z left lit src record base size pos byte room
  have limit : z.log2 < 8 := (Nat.log2_lt (by omega : z ≠ 0)).mpr byte
  have sum : rv.plus z.log2 (8*(n-1)) = bits :=
    (Nat.mod_eq_of_lt (by omega : z.log2+8*(n-1) < 2^64)).trans (Nat.add_comm ..)
  have bound := i.field_bound
  have save := i.store_step rv t (j-2)
  rw [show j-2+2 = j by omega, top, length, atLit, sum,
    show rv.plus lit (i.field+8) = lit+(i.field+8) from Nat.mod_eq_of_lt (by omega)] at save
  dsimp only at save
  refine ⟨j-2, put t i.bitsReg bits, by omega, ?_, next bits⟩
  unfold u
  rw [step, save, show rv.low bits = bits from Nat.mod_eq_of_lt (by unfold bits; omega), Trace.drive]

end RegScript.RVReadLiterals.Jump
