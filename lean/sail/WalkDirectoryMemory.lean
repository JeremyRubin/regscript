import WalkDirectoryRow

/-! A later call can write its own summary and scanner scratch. Earlier
  summaries and the next body pointer must survive every iteration. -/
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

def RowChanges (v : Registers) (lo n : Nat) (a m : RAM) : Prop :=
  ∀ k, (k < v 2-4000 ∨ v 2 ≤ k) → (k < v 12 ∨ v 12+472 ≤ k) →
    (∀ j, lo ≤ j → j < n → k < row v j+16 ∨ row v j+24 ≤ k) → a k = m k

theorem RowChanges.refl : RowChanges v i n m m := fun _ _ _ _ => rfl

theorem RowChanges.prepend (tail : RowChanges v (i+1) n z a)
    (head : RoutineChanges v (row v i) a m) (bound : i < n) :
    RowChanges v i n z m := by
  intro k sp rd other
  exact (tail k sp rd (fun j lo hi => other j (by omega) hi)).trans
    (head k sp rd (other i (by omega) bound))

theorem RowChanges.visit (earlier : RowChanges v 0 n a m)
    (head : RoutineChanges v (row v i) z a) (bound : i < n) :
    RowChanges v 0 n z m :=
  fun k sp rd other => (head k sp rd (other i (by omega) bound)).trans (earlier k sp rd other)

theorem RowChanges.keepPeak (later : RowChanges v (i+1) n z a)
    (region : Region domain v 8 (row v i+16)) (value : Peaks (row v i) a peak) :
    Peaks (row v i) z peak := by
  have := region.stack
  have := region.state
  refine ⟨(read_same _ _ ?_).trans value.repeatCount, (read_same _ _ ?_).trans value.branchCount,
    value.small, value.narrow⟩
  all_goals
    intro k lo hi
    apply later k (by omega) (by omega)
    intro j gt _
    left
    unfold row at *
    omega

def Recorded (v : Registers) (i : Nat) (a : RAM) (defs : List ReleaseControl.Routine) : Prop :=
  ∀ j defn, defs[j]? = some defn → Peaks (row v (i+j)) a defn.peak

theorem Recorded.cons {defn : ReleaseControl.Routine}
    (head : Peaks (row v i) a defn.peak) (tail : Recorded v (i+1) a defs) :
    Recorded v i a (defn::defs) := by
  intro j entry found
  cases j with
  | zero => cases found; exact head
  | succ j =>
    rw [show i+(j+1) = i+1+j by omega]
    exact tail j entry found

/-- A directory is available in RAM independently of scratch space and
the values of its summary words. The pointer and length fields of each
descriptor, the input slices and all read-only directory cells are fixed. -/
structure TableInput (domain : Nat → Prop) (v : Registers) (m : RAM)
    (n origin addr : Nat) (bytes : List Nat) (d : Nat) (dir : ReleaseControl.Directory) : Prop where
  narrow : n ≤ 255
  count : ∀ a, RowChanges v 0 n a m → Cell domain v a 4 (v 2+9728) n
  body : ∀ a, RowChanges v 0 n a m → ∀ i b, (dir.starts.2.zip dir.routines)[i]? = some b →
    Row domain v a i origin b ∧ Source domain v (origin+b.1) addr bytes b.2 a ∧
      Contents domain v a d (origin+b.1) dir (some b.1)

theorem TableInput.call (data : TableInput domain v m n origin addr bytes d dir)
    (same : RowChanges v 0 n a m) (bound : i < n)
    (found : (dir.starts.2.zip dir.routines)[i]? = some body) :
    RoutineInput domain v a (row v i) (origin+body.1) addr bytes body.2 d dir body.1 := by
  intro z writes
  have step : RoutineChanges v (row v i) z a := fun k _ _ beyond => writes k beyond
  exact (data.body z (same.visit step bound) i body found).2

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
