import ExecBankCursorState

/-! Bound the computed age by the live count before copying it back.
  Only the successful path writes a slot or the caller's age output. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

private theorem Code.publish (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (entry : Ready s w (ptr (start+62))) (cover : Covers s z domain)
    (frame : Frame domain v w pc z)
    (dest : w 8 = age) (ageFits : age+8 ≤ 2^64) (ageAway : v 2 ≤ age)
    (read : readLE z 4 (base v+8) = value) :
    PolicyOp.Answer text domain s v pc (storeLE z 8 age value) true := by
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := put (put w 10 (rv.plus 0 1)) 11 value
  have held : Frame domain v t pc (storeLE z 8 age value) :=
    ((frame.put 10 _ (by decide)).put 11 _ (by decide)).keep (.refl _)
      (fun i lo hi => store_outside _ _ _ _ _ (by omega))
  apply held.answer code.layout image (fuel := 4) _ rfl
  apply image.segment (by decide) entry cover
  rw [code.done, dest, frame.sp,
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus age 0 = age from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
    read (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

theorem Code.commit (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+55) w a) (frame : Frame domain v w pc a)
    (data : Bound domain v pool bank age pos id m a)
    (where_ : w 8 = pos) (dest : w 14 = age) (word : w 11 = value) (fits : value < 2^32) :
    Link.ThroughMemory text domain
      (fun back => Result text domain back v pc bank age pos id m (some value)) s := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := data.space.outputs
  have := data.space.room
  have := data.space.fits
  have apart := data.space.apart
  change pos+4 ≤ base v ∨ pool+1847 ≤ pos at apart
  let tmp := storeLE a 4 (base v+8) value
  let r := put (writeArgs rv w) 1 (address (start+62))
  have prep : Link.AtPC text domain s (fuel+5) (start+60) (writeArgs rv w) tmp := by
    apply hit.then_segment image (by decide)
    rw [code.write,frame.sp,word,show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (show rv.low value = value from Nat.mod_eq_of_lt fits)
      (Link.Reaches.tail _ _ _ _)
  have invoke : Link.AtPC text domain s (fuel+7) 49152 r tmp :=
    prep.then_tail image (by decide) (Replay.direct_call code.set _)
  have live : Frame domain v r pc tmp := by
    have same : Frame domain v w pc tmp :=
      frame.keep (.refl _) (fun i lo hi => store_outside _ _ _ _ _ (by omega))
    unfold r writeArgs
    dsimp only
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact same
  have toPtr : r 10 = pos := by
    change rv.plus (w 8) 0 = _
    rw [where_]
    exact Nat.mod_eq_of_lt (by omega)
  have fromPtr : r 11 = base v+8 := by
    change rv.plus (w 2) 8 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have len : r 12 = 4 := rfl
  have out : r 8 = age := by
    change rv.plus (w 14) 0 = _
    rw [dest]
    exact Nat.mod_eq_of_lt (by omega)
  have abi : Link.CopyCall domain r (start+62) := by
    refine ⟨⟨rfl, by omega, ?_, by omega, ?_⟩, by omega⟩
    · rw [toPtr, len]
      exact data.space.word
    exact fun i lo hi => frame.stack.mapped i (by omega) (by omega)
  refine .copy invoke abi ?_
  intro back u ready cover regs
  rw [toPtr, fromPtr, len] at cover
  let copy := Link.moveBytes tmp pos (base v+8) 4
  have unchanged : ∀ i, base v+8 ≤ i → i < v 2 → copy i = tmp i :=
    fun i lo hi => if_neg (by omega)
  have restore : Frame domain v u pc copy :=
    live.resume regs fun i lo hi => unchanged i (by omega) hi
  have read : readLE copy 4 (base v+8) = value :=
    (read_same _ _ (fun i lo hi => unchanged i lo (by omega))).trans (read_store _ _ _ _ fits)
  have answer := code.publish image ready cover restore
    ((regs 8 (by decide) rfl).trans out) (by omega) (by omega) read
  refine .done ⟨_, answer, ?_, ?_, ?_⟩
  · refine (read_same _ _ (fun i lo hi => ?_)).trans data.output
    rw [store_outside _ _ _ _ _ (by omega), Link.moveBytes, if_neg (by omega)]
    exact store_outside _ _ _ _ _ (by omega)
  · intro i away
    unfold Outside at away
    rw [store_outside _ _ _ _ _ away.2.2, update]
    by_cases inside : pos ≤ i ∧ i < pos+4
    · exact sent m a pos (base v+8) i value inside
    rw [store_outside m _ _ _ _ (by omega), Link.moveBytes, if_neg inside]
    exact (store_outside _ _ _ _ _ (by omega)).trans (data.same i away)
  intro x eq
  cases eq
  exact read_store _ _ _ _ (by omega)

private theorem bankField (op : Alu) (w : Registers) :
    bankRegs op w 10 = op.plus (w 10) (op.minus (op.right (op.left (w 15) 32) 27)
      (op.right (op.left (w 15) 32) 29)) := rfl

theorem Code.bounded (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+48) w a)
    (frame : Frame domain v w pc a) (data : Bound domain v pool bank age pos id m a)
    (where_ : w 8 = pos) (dest : w 14 = age) (word : w 11 = value)
    (poolEq : w 10 = pool) (which : w 15 = id) (live : readLE m 4 (pool+24 * id+12) = count) :
    Link.ThroughMemory text domain
      (fun back => Result text domain back v pc bank age pos id m
        (if value < count then some value else none)) s := by
  let u := bankRegs rv w
  let t := put u 10 count
  have small := data.small
  have room := data.space.room
  have ptr : u 10 = pool+24 * id := by
    unfold u
    rw [bankField, poolEq, which]
    exact rowOffset small (by omega)
  have ready : Frame domain v t pc a := by
    unfold t u bankRegs
    dsimp only
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have step : Link.AtPC text domain s (fuel+7)
      (if value ≥ count then start+66 else start+55) t a := by
    apply hit.then_segment image (by decide)
    rw [code.limit]
    dsimp only
    unfold u at ptr
    rw [ptr, show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.space.mapped i (by omega) (by omega))
      (data.row.trans live) ?_
    have cmp : t 11 ≥ t 10 ↔ value ≥ count := by
      rw [show t 10 = count from rfl, show t 11 = value from word]
    by_cases fail : value ≥ count
    · rw [if_pos fail, if_pos (cmp.mpr fail)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg fail, if_neg (mt cmp.mp fail)]
    exact Link.Reaches.tail _ _ _ _
  by_cases valid : value < count
  · rw [if_pos valid]
    rw [if_neg (Nat.not_le.mpr valid)] at step
    have limit : count < 2^32 := live ▸ read_fits m 4 _
    exact code.commit image step ready data where_ dest word (by omega)
  rw [if_neg valid]
  rw [if_pos (Nat.le_of_not_lt valid)] at step
  exact .done (data.abort ready code image step)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
