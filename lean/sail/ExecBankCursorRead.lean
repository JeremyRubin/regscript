import ExecBankCursorState

/-! Read an unaligned age via memcpy and apply the widened signed delta.
  A negative result branches to failure before reading the bank count. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel pool bank age pos id count prev selector n table len value : Nat}

theorem Code.readAge (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+29) w a) (frame : Frame domain v w pc a)
    (data : Bound domain v pool bank age pos id m a)
    (where_ : w 8 = pos) (poolEq : w 10 = pool) (arg : w 12 = rv.signed 32 n)
    (bankEq : w 13 = bank) (ageEq : w 14 = age) (old : readLE m 4 pos = prev) :
    Link.ThroughMemory text domain (fun back => ∃ t z, Frame domain v t pc z ∧
      Bound domain v pool bank age pos id m z ∧
      t 8 = pos ∧ t 9 = pool ∧ t 18 = age ∧ t 19 = bank ∧ t 20 = rv.signed 32 n ∧
      readLE z 4 (base v+12) = prev ∧ Ready back t (ptr (start+38)) ∧ Covers back z domain) s := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have := data.space.outputs
  have := data.space.room
  have := data.space.fits
  have apart := data.space.apart
  change pos+4 ≤ base v ∨ pool+1847 ≤ pos at apart
  let u := put (readArgs rv w) 1 (address (start+38))
  have prep := hit.then_tail image (by decide) (code.read rv w)
  have invoke : Link.AtPC text domain s (fuel+9) 49152 u a :=
    prep.then_tail image (by decide) (Replay.direct_call code.get _)
  have live : Frame domain v u pc a := by
    unfold u readArgs
    dsimp only
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact frame
  have toPtr : u 10 = base v+12 := by
    change rv.plus (w 2) 12 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have fromPtr : u 11 = pos := by
    change rv.plus (w 8) 0 = _
    rw [where_]
    exact Nat.mod_eq_of_lt (by omega)
  have len : u 12 = 4 := rfl
  have abi : Link.CopyCall domain u (start+38) := by
    refine ⟨⟨rfl, by omega, ?_, by omega, ?_⟩, by omega⟩
    · exact fun i lo hi => frame.stack.mapped i (by omega) (by omega)
    rw [fromPtr, len]
    exact data.space.word
  refine .copy invoke abi ?_
  intro back t ready cover held
  rw [toPtr, fromPtr, len] at cover
  let z := Link.moveBytes a (base v+12) pos 4
  have argFits : w 12 < 2^64 := by
    obtain ⟨_, _, before, _⟩ := hit
    obtain ⟨x, eq, _⟩ := before.gprs 11
    change x.toNat = w 12 at eq
    rw [← eq]
    exact x.isLt
  refine .done ⟨t, z, live.resume held (fun i lo hi => if_neg (by omega)),
    data.keep (fun i away => if_neg (by omega)), (held 8 (by decide) rfl).trans where_, ?_, ?_, ?_, ?_,
    (copied _ _ _).trans (data.slot.trans old), ready, cover⟩
  · rw [held 9 (by decide) rfl]
    change rv.plus (w 10) 0 = _
    rw [poolEq]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [held 18 (by decide) rfl]
    change rv.plus (w 14) 0 = _
    rw [ageEq]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [held 19 (by decide) rfl]
    change rv.plus (w 13) 0 = _
    rw [bankEq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [held 20 (by decide) rfl]
  exact (show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (by omega)).trans arg

theorem Code.advance (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (ready : Ready s w (ptr (start+38))) (cover : Covers s a domain)
    (frame : Frame domain v w pc a) (arg : w 20 = rv.signed 32 n) (fits : n < 2^32)
    (prevEq : readLE a 4 (base v+12) = prev) :
    ∃ t, Frame domain v t pc a ∧ t 8 = w 8 ∧ t 9 = w 9 ∧ t 18 = w 18 ∧ t 19 = w 19 ∧
      (0 ≤ ReleaseBatch.nextAge prev n → t 11 = (ReleaseBatch.nextAge prev n).toNat) ∧
      Link.AtPC text domain s 7
        (if ReleaseBatch.nextAge prev n < 0 then start+66 else start+45) t a := by
  have := frame.stack.top
  have := frame.stack.fits 2
  have small : prev < 2^32 := prevEq ▸ read_fits a 4 _
  let t := relative rv w prev
  have facts : (rv.signedKey (t 11) < rv.signedKey 0 ↔ ReleaseBatch.nextAge prev n < 0) ∧
      (0 ≤ ReleaseBatch.nextAge prev n → t 11 = (ReleaseBatch.nextAge prev n).toNat) := by
    have field (op : Alu) : relative op w prev 11 =
        op.plus (op.xor (op.shift (w 20) 1) (srai (op.left (w 20) 63) 63)) prev := rfl
    unfold t
    rw [field, arg]
    exact distance fits small
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, facts.2, ?_⟩
  · unfold t relative
    dsimp only
    iterate 6 refine Frame.put ?_ _ _ (by decide)
    exact frame
  apply image.segment (by decide) ready cover
  rw [code.delta, frame.sp, show rv.plus (base v) 12 = base v+12 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) prevEq ?_
  by_cases neg : ReleaseBatch.nextAge prev n < 0
  · rw [if_pos neg]
    dsimp only
    rw [if_pos (facts.1.mpr neg)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg neg]
  dsimp only
  rw [if_neg (mt facts.1.mp neg)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
