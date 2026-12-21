import RegScript.RV.Match.Frame

/-! Executing the linked instructions leaves the image at each external
call. Check the ranges before applying the memcpy memory contract, then
resume at the link set by JALR. Allow arbitrary caller-saved clobbers. -/
namespace RegScript.RVPagedMatch
open RV64 FourHNative

set_option maxRecDepth 8192

/-- The permanent loop state, the fragment length, distance and
destination survive every copy. The caller may repurpose x21,
x22 and x25 between calls. -/
def SameLoop (s t : Registers) : Prop :=
  ∀ i, volatile i = false → i ≠ 1 → i ≠ 21 → i ≠ 22 → i ≠ 25 → t i = s i

theorem SameLoop.refl (s : Registers) : SameLoop s s := fun _ _ _ _ _ _ => rfl

theorem SameLoop.trans {s t u : Registers} (a : SameLoop s t) (b : SameLoop t u) :
    SameLoop s u := fun i v p q r h => (b i v p q r h).trans (a i v p q r h)

theorem _root_.RegScript.RV64.Restores.loop {s t : Registers} (restored : Restores s t) : SameLoop s t :=
  fun i v p _ _ _ => restored i p v

def resume (fuel : Nat) (args result : Registers) :=
  dispatch code.length (jalrTarget (args 1) 0) result (execute rv code fuel)

def SafeRanges (base capacity dst src width : Nat) : Prop :=
  base+capacity ≤ 2^64 ∧ 0 < width ∧
    base ≤ dst ∧ dst+width ≤ base+capacity ∧
    base ≤ src ∧ src+width ≤ base+capacity ∧
    (src+width ≤ dst ∨ dst+width ≤ src)

/-- A bounded number of external calls, with a separate instruction
budget for each segment. The postcondition identifies the exact
continuation and memory that must be reached on every host return. -/
inductive Copies (base capacity fuel : Nat) (finish : Trace → RAM → Prop) :
    Nat → Trace → RAM → Prop where
  | done {left tr mem} (complete : finish tr mem) :
      Copies base capacity fuel finish left tr mem
  | call {left args mem}
      (safe : SafeRanges base capacity (args 10) (args 11) (args 12))
      (next : ∀ result, Restores args result →
        Copies base capacity fuel finish left (resume fuel args result)
          (copyBytes mem (args 11) (args 10) (args 12))) :
      Copies base capacity fuel finish (left+1) (.tail 0x12000 args) mem

theorem resume_at {args : Registers} {pc : Nat} (fuel : Nat) (result : Registers)
    (link : args 1 = address pc) (inside : pc ≤ 194) :
    resume fuel args result = execute rv code fuel pc result := by
  have size : code.length = 223 := by decide +kernel
  have bound : address pc < 2^64 := by unfold address origin; omega
  have aligned : address pc % 4 = 0 := by unfold address origin; omega
  have inImage : origin ≤ address pc ∧ address pc < address code.length := by
    rw [size]
    unfold address origin
    omega
  have relative : (address pc - origin) / 4 = pc := by unfold address; omega
  rw [resume, link, target_aligned bound aligned, dispatch, if_neg (fun h => h aligned),
    if_pos inImage, relative]

/-- The actual link selects the next segment. The rule also checks the
pointers and length in the argument registers against the proved spans. -/
theorem issue_copy {args : Registers} {pc base capacity fuel left dst src width : Nat}
    {finish : Trace → RAM → Prop} {mem : RAM}
    (link : args 1 = address pc) (inside : pc ≤ 194)
    (toPtr : args 10 = dst) (fromPtr : args 11 = src) (count : args 12 = width)
    (safe : SafeRanges base capacity dst src width)
    (next : ∀ result, Restores args result →
      Copies base capacity fuel finish left (execute rv code fuel pc result)
        (copyBytes mem src dst width)) :
    Copies base capacity fuel finish (left+1) (.tail 0x12000 args) mem := by
  apply Copies.call
  · rw [toPtr, fromPtr, count]
    exact safe
  · intro result saved
    rw [resume_at _ _ link inside, toPtr, fromPtr, count]
    exact next result saved

end RegScript.RVPagedMatch
