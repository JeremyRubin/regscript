import WalkIfModel

/-! The helper saves both ends and clears the trailing four bytes of
  an IF slot. The walker increments the depth only after the return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}
  {mid stop : Nat}

def save (v : Registers) (n len mid stop : Nat) (m : RAM) :=
  let ptr := v 12+12*n
  let a := storeLE m 4 (ptr+24) len
  let a := storeLE a 4 (ptr+28) stop
  let a := storeLE a 4 (ptr+32) 0
  storeLE a 8 (v 12+8) mid

def deepen (v : Registers) (n : Nat) (a : RAM) := storeLE a 4 (v 12+460) (n+1)

theorem save.outside (i : Nat) (away : i < v 12+8 ∨ v 12+16 ≤ i)
    (other : i < v 12+12*n+24 ∨ v 12+12*n+36 ≤ i) :
    save v n len mid stop m i = m i := by
  unfold save
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem save.depth (small : fs.length < 36) (fields : ScanStack v m fs) :
    readLE (save v fs.length len mid stop m) 4 (v 12+460) = fs.length :=
  (read_same _ _ fun i lo hi => save.outside i (by omega) (by omega)).trans fields.depth

private theorem highZero (a : RAM) (ptr : Nat) :
    readLE (storeLE a 4 (ptr+32) 0) 2 (ptr+34) = 0 := by
  simp only [readLE, storeLE]
  simp

theorem savedState (small : fs.length < 36) (fits : len < 2^32)
    (within : pos+yes+no ≤ len) (fields : ScanStack v m fs)
    (cursor : readLE m 8 (v 12+16) = pos) :
    ScanState v (deepen v fs.length (save v fs.length len (pos+yes) (pos+yes+no) m))
      (pushed pos len yes no fs) := by
  unfold deepen pushed
  refine ⟨?_, ?_, read_store _ _ _ _ (by omega), ?_, ⟨?_, ?_⟩, ?_, fields.frames.keep ?_⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact (read_same _ _ fun i lo hi => save.outside i (by omega) (by omega)).trans cursor
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    have eq := (read_same _ _ fun i lo hi =>
      save.outside (v := v) (n := fs.length) (len := len) (mid := pos+yes) (stop := pos+yes+no)
        i (by omega) (by omega)).trans fields.loops
    simpa [loops] using eq
  · unfold save
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ fits
  · unfold save
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold save
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact highZero _ _
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega)]
  exact save.outside i (by omega) (by omega)

theorem save.nested (active : Nested layout domain v pc u m w a)
    (h : Caller domain v pc p len) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : n < 36) :
    let z := save v n len mid stop a
    Nested layout domain v pc u z w z := by
  have := layout.below h
  have := layout.top h
  have := h.top
  have := active.outer.sp
  have := h.room
  refine ⟨active.outer.keep (Restores.refl _) ?_, fun _ _ _ => rfl,
    active.sp, active.fixed, ?_⟩
  · intro i lo hi
    exact save.outside i (by omega) (by omega)
  intro x mem
  have := layout.bounds x mem
  exact (read_same _ _ fun i lo hi => save.outside i (by omega) (by omega)).trans
    (active.saved x mem)

theorem scanStack (fields : ScanStack v m fs) (small : fs.length ≤ 36)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12) (same : Outside v a m) :
    ScanStack v a fs :=
  fields.keep small fun i lo hi => same i (by omega) (by omega)

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
