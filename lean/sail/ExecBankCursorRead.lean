import ExecBankCursorState

/-! A relative cursor is read directly from the aligned age table. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

structure Ready (v w : Registers) (pc age pool selector id : Nat) : Prop extends Frame v w pc where
  ageOut : w 14 = age
  machine : w 15 = pool
  slotIndex : w 16 = (selector-1)/2
  bankId : w 17 = id
  ok : w 10 = 1

theorem Code.advance (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+17) w a)
    (ready : Ready v w pc age pool selector id)
    (data : Bound domain v pool bank age (Cursor.position table selector) id m a)
    (ptr : readLE m 8 (pool+1568) = table)
    (arg : w 12 = rv.signed 32 n) (small : n < 2^32)
    (previous : readLE m 4 (Cursor.position table selector) = prev) :
    ∃ t, Ready v t pc age pool selector id ∧
      (0 ≤ ReleaseBatch.nextAge prev n → t 11 = (ReleaseBatch.nextAge prev n).toNat) ∧
      Link.AtPC text domain s (fuel+10)
        (if ReleaseBatch.nextAge prev n < 0 then start+39 else start+27) t a := by
  let r := put (put w 11 table) 13 (rv.left (w 16) 2)
  let t := relative rv (put r 11 (rv.plus table (r 13))) prev
  have previousSmall : prev < 2^32 := previous ▸ read_fits m 4 _
  have sum := distance small previousSmall
  have value : t 11 =
      rv.plus (rv.xor (rv.shift (rv.signed 32 n) 1)
        (srai (rv.left (rv.signed 32 n) 63) 63)) prev := by
    rw [← arg]; rfl
  refine ⟨t, ⟨?_, ready.ageOut, ready.machine, ready.slotIndex, ready.bankId, ready.ok⟩,
    fun h => value.trans (sum.2 h), ?_⟩
  · unfold t relative r
    dsimp only
    iterate 9 refine Frame.put ?_ _ _ (by decide)
    exact ready.toFrame
  have := data.space.room
  apply hit.then_segment image (by decide)
  rw [code.delta, ready.machine, show rv.plus pool 1568 = pool+1568 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.space.mapped i (by omega) (by omega))
    (data.tablePtr.trans ptr) ?_
  change Link.Reaches _ (.read 4 (rv.plus (rv.plus table (rv.left (w 16) 2)) 0) _) _ _
  rw [pointer ready.slotIndex data.space.fits]
  refine Link.Reaches.load data.space.word (data.slot.trans previous) ?_
  have negative : rv.signedKey (t 11) < rv.signedKey 0 ↔ ReleaseBatch.nextAge prev n < 0 :=
    by rw [value]; exact sum.1
  change Link.Reaches _ (if rv.signedKey (t 11) < rv.signedKey 0 then _ else _) _ _
  simp only [negative]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
