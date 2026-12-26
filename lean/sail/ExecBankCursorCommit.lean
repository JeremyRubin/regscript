import ExecBankCursorRead
import SourceRingIndex

/-! The age update and output write occur only for an in-range bank slot. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

private theorem Code.commit (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+33) w a)
    (ready : Ready v w pc age pool selector (w 17))
    (data : Bound domain v pool bank age (Cursor.position table selector) id m a)
    (ptr : readLE m 8 (pool+1568) = table)
    (word : w 11 = value) (fits : value < 2^32) :
    Result text domain s v pc bank age (Cursor.position table selector) id m (some value) := by
  let p := Cursor.position table selector
  let r := put (put w 12 table) 16 (rv.left (w 16) 2)
  let t := put r 12 (rv.plus table (r 16))
  let z := storeLE (storeLE a 4 p value) 8 age value
  have := data.space.outputs
  have := data.space.room
  have apart : p+4 ≤ v 2 ∨ pool+1847 ≤ p := data.space.apart
  have frame : Frame v t pc := by
    unfold t r
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact ready.toFrame
  refine ⟨z, ⟨fuel+6, t, frame.kept, ready.ok, ?_⟩, ?_, ?_, ?_⟩
  · apply hit.then_segment image (by decide)
    rw [code.write, ready.machine, show rv.plus pool 1568 = pool+1568 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.space.mapped i (by omega) (by omega))
      (data.tablePtr.trans ptr) ?_
    dsimp only
    have slot (alu : Alu) : put (put (put w 12 table) 16 (alu.left (w 16) 2)) 12
        (alu.plus table (put (put w 12 table) 16 (alu.left (w 16) 2) 16)) 12 =
        alu.plus table (alu.left (w 16) 2) := rfl
    rw [slot, pointer ready.slotIndex data.space.fits, word, ready.ageOut,
      show rv.plus age 0 = age from Nat.mod_eq_of_lt (by omega), ready.link,
      target_aligned ready.fits (by unfold address origin; omega), dispatch_zero]
    exact Link.Reaches.store (show rv.low value = value from Nat.mod_eq_of_lt fits)
      (.store rfl (.tail _ _ _ _))
  · refine (read_same (mem := z) (other := a) 4 bank ?_).trans data.output
    intro i lo hi
    unfold z
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]
  · intro i out
    unfold z
    rw [store_outside _ _ _ _ _ out.2]
    change _ = storeLE m 4 p value i
    simp only [storeLE, data.same i out]
  · rintro _ h
    cases h
    exact read_store (storeLE a 4 p value) 8 age value (by omega)

theorem Code.bounded (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+27) w a)
    (ready : Ready v w pc age pool selector id)
    (data : Bound domain v pool bank age (Cursor.position table selector) id m a)
    (ptr : readLE m 8 (pool+1568) = table)
    (word : w 11 = value) (live : readLE m 4 (pool+24 * id+12) = count) :
    Result text domain s v pc bank age (Cursor.position table selector) id m
      (if value < count then some value else none) := by
  have := data.small
  have := data.space.room
  let t := put (bankRegs rv w) 12 count
  have frame : Frame v t pc := by
    unfold t bankRegs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact ready.toFrame
  have next : Link.AtPC text domain s (fuel+6)
      (if value ≥ count then start+39 else start+33) t a := by
    apply hit.then_segment image (by decide)
    rw [code.limit]
    have addr (alu : Alu) : bankRegs alu w 12 = alu.plus (w 15)
        (alu.minus (alu.left (w 17) 5) (alu.left (w 17) 3)) := rfl
    dsimp only
    rw [addr]
    rw [ready.bankId, ready.machine, SourceOp.rowOffset data.small (by omega),
      show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.space.mapped i (by omega) (by omega))
      (data.row.trans live) ?_
    change Link.Reaches _ (if t 11 ≥ t 12 then _ else _) _ _
    rw [show t 11 = value from word, show t 12 = count from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i lt
    rw [if_neg (Nat.not_le_of_lt lt)] at next
    have : count < 2^32 := by rw [← live]; exact read_fits m 4 _
    exact code.commit image next
      ⟨frame, ready.ageOut, ready.machine, ready.slotIndex, rfl, ready.ok⟩ data ptr word (by omega)
  rw [if_pos (by omega : value ≥ count)] at next
  exact data.abort frame code image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
