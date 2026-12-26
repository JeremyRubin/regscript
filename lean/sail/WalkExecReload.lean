import WalkExecPop

/-! Reload the suspended span from the program base and three
  zero-extended 32-bit fields. The interleaved stores stay below
  the return table and leave the remaining rows intact. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {f : Suspended}

def reloadRAM (v : Registers) (m : RAM) (origin : Nat) (f : Suspended) :=
  let a := storeLE m 8 (v 2+10088) (origin+f.first)
  storeLE (storeLE a 8 (v 2+10096) f.len) 8 (v 2+10104) f.pos

theorem reloadRAM.keep {k : Nat} (other : k < v 2+10088 ∨ v 2+10112 ≤ k) :
    reloadRAM v m origin f k = m k := by
  unfold reloadRAM
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

private theorem reloadValues (op : Alu) (w : Registers) (origin first len pos : Nat) :
    let t := returnRegs op w origin first
    let u := put (put t 12 len) 12 pos
    t 12 = op.plus origin first ∧ Restores w u ∧ u 11 = w 11 := by
  refine ⟨rfl, ?_, rfl⟩
  intro k _ quiet
  have free : k ≠ 12 ∧ k ≠ 13 := by simp [volatile] at quiet; omega
  simp only [returnRegs, put, free, ↓reduceIte]

theorem Driver.reload (d : Driver text domain s v w caller pc m owner (site+232))
    (code : ReturnCode (loadLinked text 0) site) (image : Link.Image text)
    (entry : DequeCaller domain v caller pc) (row : ReturnRow v m n f) (small : n < 255)
    (idx : w 10 = n) (slot : w 11 = returnAddress v n)
    (programBase : readLE m 8 (v 10+72) = origin) (fits : origin+f.first < 2^64) :
    ∃ t, Driver text domain s v t caller pc (reloadRAM v m origin f) owner
      (if n ≠ 0 then site+242 else site+241) ∧ t 11 = returnAddress v n := by
  obtain ⟨fuel, hit⟩ := d.hit
  have := entry.low
  have := entry.top
  have := entry.machine
  have := entry.room
  have := entry.high
  obtain ⟨lo, hi⟩ := returnAddress.bound (v := v) small
  obtain ⟨ptr, same, kept⟩ := reloadValues rv w origin f.first f.len f.pos
  let t := put (put (returnRegs rv w origin f.first) 12 f.len) 12 f.pos
  have step : Link.AtPC text domain s (fuel+9) (if n ≠ 0 then site+242 else site+241)
      t (reloadRAM v m origin f) := by
    apply hit.then_segment image (by decide)
    rw [code.reader, d.args.baseAddress, d.args.machine, slot, idx,
      show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (returnAddress v n) 0 = returnAddress v n from Nat.mod_eq_of_lt (by omega),
      show rv.plus (returnAddress v n) 4 = returnAddress v n+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (returnAddress v n) 8 = returnAddress v n+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 360 = v 2+10088 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 368 = v 2+10096 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 2+9728) 376 = v 2+10104 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k a b => entry.mapped k (by omega) (by omega)) programBase ?_
    refine Link.Reaches.load (fun k a b => entry.stack k (by omega) (by omega)) row.first ?_
    dsimp only
    rw [ptr, show rv.plus origin f.first = origin+f.first from Nat.mod_eq_of_lt fits]
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load (x := f.len) (fun k a b => entry.stack k (by omega) (by omega)) ?_ ?_
    · rw [read_disjoint _ _ _ _ _ _ (by omega)]
      exact row.len
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load (x := f.pos) (fun k a b => entry.stack k (by omega) (by omega)) ?_ ?_
    · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
      exact row.pos
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  exact ⟨_, d.update step same (fun k a b => reloadRAM.keep (by omega)), kept.trans slot⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
