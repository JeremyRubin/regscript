import BatchInvokeSlot

/-! Save the caller's offset relative to program_start, its bounded
  length and cursor, the shared depth, and the BATCH flag. SUBW
  followed by SW preserves every 32-bit offset, even with bit 31 set. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel origin table : Nat}
  {count : Nat} {live peak : RoutineDepth.Frames}
variable {first len pos depth : Nat}

structure Snapshot (domain : Nat → Prop) (v : Registers) (m : RAM)
    (origin first len pos depth : Nat) : Prop where
  machine : v 10+360 ≤ 2^64
  machineAt : Mapped domain 360 (v 10)
  reader : v 11+24 ≤ 2^64
  readerAt : Mapped domain 24 (v 11)
  program : readLE m 8 (v 10+80) = origin
  data : readLE m 8 (v 11) = origin+first
  length : readLE m 8 (v 11+8) = len
  cursor : readLE m 8 (v 11+16) = pos
  bounds : first < 2^32 ∧ len < 2^32 ∧ pos < 2^32 ∧ depth < 256

def saveReader (m : RAM) (p first len pos depth : Nat) (batch : Bool) :=
  let a := storeLE (storeLE m 4 p first) 4 (p+4) len
  let a := storeLE (storeLE a 4 (p+8) pos) 1 (p+12) depth
  storeLE a 1 (p+13) batch.toNat

theorem saveReader.keep {k : Nat} {batch : Bool} (away : k < p ∨ p+14 ≤ k) :
    saveReader m p first len pos depth batch k = m k := by
  unfold saveReader
  iterate 5 rw [store_outside _ _ _ _ _ (by omega)]

private theorem offsetWord (bound : first < 2^32) :
    rv.low (rv.subWord (origin+first) origin) = first := by
  simp only [rv, subw, sx]
  split <;> omega

private theorem snapshotValues (op : Alu) (w : Registers) (data origin len pos : Nat) :
    let t := callSnapshot op w data origin len pos
    Fixed w t ∧ t 26 = w 26 ∧ t 12 = op.plus (w 13) (w 12) ∧ t 10 = op.subWord data origin ∧
      t 13 = len ∧ t 15 = pos ∧ t 11 = w 11 ∧ t 23 = w 23 :=
  ⟨((((((Fixed.refl w).put 10 _ (by decide)).put 14 _ (by decide)).put 12 _
    (by decide)).put 13 _ (by decide)).put 15 _ (by decide)).put 10 _
    (by decide), rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem batchByte (h : Active domain v pc d w m) :
    rv.byte (w 23) = (decide (v 12 = 0x5d)).toNat := by
  rw [h.batch]
  split <;> rename_i test <;> simp [test] <;> rfl

theorem InCall.save (h : InCall text domain s v w pc d ptr m (l.start+156))
    (run : Invoke text l) (data : Snapshot domain v m origin first len pos depth)
    (level : w 11 = depth) (index : w 12 = 16*n) (tab : w 13 = table)
    (room : table+16*n+16 ≤ 2^64) (apart : v 2 ≤ table+16*n) :
    ∃ t, InCall text domain s v t pc d ptr
      (saveReader m (table+16*n) first len pos depth (decide (v 12 = 0x5d))) (l.start+167) := by
  obtain ⟨fuel, hit⟩ := h.hit
  obtain ⟨keep, desc, slot, difference, size, cursor, shared, marker⟩ :=
    snapshotValues rv w (origin+first) origin len pos
  have := data.machine
  have := data.reader
  obtain ⟨bound, length, position, narrow⟩ := data.bounds
  rw [index, tab, show rv.plus table (16*n) = table+16*n from Nat.mod_eq_of_lt (by omega)] at slot
  let p := table+16*n
  have step : Link.AtPC text domain s (fuel+11) (l.start+167)
      (callSnapshot rv w (origin+first) origin len pos)
      (saveReader m p first len pos depth (decide (v 12 = 0x5d))) := by
    apply hit.then_segment run.image (by decide)
    rw [run.code.save, h.state.machine, h.state.reader,
      show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 80 = v 10+80 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) data.data ?_
    refine Link.Reaches.load (fun k lo hi => data.machineAt k (by omega) (by omega)) data.program ?_
    refine Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) data.length ?_
    refine Link.Reaches.load (fun k lo hi => data.readerAt k (by omega) (by omega)) data.cursor ?_
    dsimp only
    rw [slot, difference, size, cursor, shared, marker, level, batchByte h.state, offsetWord bound,
      show rv.low len = len from Nat.mod_eq_of_lt length,
      show rv.low pos = pos from Nat.mod_eq_of_lt position,
      show rv.byte depth = depth from Nat.mod_eq_of_lt narrow,
      show rv.plus (table+16*n) 0 = p from Nat.mod_eq_of_lt (by omega),
      show rv.plus (table+16*n) 4 = p+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (table+16*n) 8 = p+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (table+16*n) 12 = p+12 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (table+16*n) 13 = p+13 from Nat.mod_eq_of_lt (by omega)]
    iterate 5 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  exact ⟨_, h.write step keep desc (fun k lo => saveReader.keep (by omega))⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
