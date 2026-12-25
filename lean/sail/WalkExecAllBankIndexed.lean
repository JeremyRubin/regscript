import WalkExecAllAgeTag
import WalkExecAllBankAgeSource
import ExecBankAgeRegister
import WalkExecAllBankBranches

/-! Execute every preflight-accepted age operand for READ and BWRITE. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge BankSemantics

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {v w u : Registers}
  {m a z : RAM} {lengths storage slots pos cursor pc start id op fuel : Nat}
  {b tag : UInt8} {work : Work} {calls : UInt32} {bs tail rest : Bytes}
  {age : Option BankAge} {bank : ReleaseMachine.Bank}
  {policy take reader writer cell : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

private theorem BaseHandler.bankOther
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (store : BankOp.Age.StoreCode (loadLinked e.text 0) start)
    (ordinal : BankOp.Age.OrdinalCode (loadLinked e.text 0) start)
    (reg : BankOp.Age.RegisterCode (loadLinked e.text 0) start)
    (done : BankAged e lengths storage start op effects defs)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : SliceCaller e v pc b m) (dst : b.toNat%16 < 15)
    (found : st.banks[id]? = some bank)
    (active : BankOp.Active e.domain v w pc m id op (poolBase e.v))
    (hit : Link.AtPC e.text e.domain s fuel (start+361) w m)
    (operand : w 12 = tag.toNat)
    (wide : 64 ≤ tag.toNat) (single : ¬ (240 ≤ tag.toNat ∧ tag.toNat ≤ 247))
    (short : tag.toNat ≠ 255) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (addressed k.ids.head? b id (decide (op = 6)) (some (.indexed tag 0)) dst st)
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  obtain ⟨_, data, value, index, step⟩ := ordinal.classify handler.move.image hit active operand
  rw [addressed_indexed, plainAge, if_neg (Nat.not_lt.mpr wide), if_neg single, if_neg short]
  by_cases range : 192 ≤ tag.toNat ∧ tag.toNat < 207
  · rw [if_pos range] at step
    rw [dif_pos range]
    have source := ready.cells.bankAgeSource handler caller ⟨tag.toNat-192,by omega⟩
    obtain ⟨z, same, result⟩ :=
      reg.run layout store handler.move.image step data value (index range) range source
    obtain ⟨held, next⟩ := ready.ageScratch handler caller same
    exact handler.ageResult done next held dst found result
  rw [if_neg range] at step
  rw [dif_neg range]
  exact handler.relativeAge layout ordinal store done ready caller dst found data step value wide

theorem BaseHandler.bankIndexed {word helper : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : BankOp.Layout (loadLinked e.text 0) start)
    (code : BankOp.Age.Code (loadLinked e.text 0) start)
    (store : BankOp.Age.StoreCode (loadLinked e.text 0) start)
    (literal : BankOp.Age.WordCode (loadLinked e.text 0) start word)
    (ordinal : BankOp.Age.OrdinalCode (loadLinked e.text 0) start)
    (reg : BankOp.Age.RegisterCode (loadLinked e.text 0) start)
    (call : BankOp.Cursor.CallCode (loadLinked e.text 0) start word helper)
    (linked : BankOp.Cursor.Code (loadLinked e.text 0) helper)
    (leaf : Link.Leaf e.text word ulebBytes)
    (apart : WorkspaceSeparation e.workspace slots e.width (e.caller 11) e.program.length
      e.addr e.bytes.length)
    (mode : op = 0 ∨ op = 6)
    (done : BankAged e lengths storage start op effects defs) :
    BankIndexed e lengths storage start op effects defs := by
  intro k pos tail rest st m work calls cursor b v pc id bank u s fuel kind age
    ready caller dst found active hit indexed read
  rw [body_indexed mode]
  cases ageFields indexed read with
  | @short tag rest small =>
    obtain ⟨_, _, held, next, data, step⟩ := handler.ageTag code ready caller active hit
    rw [if_pos small] at step
    have result := BankOp.Age.store store.literal store.direct (.inl rfl)
      handler.move.image step (BankOp.Age.Live.ofActive data.toActive) data.value
      (by have := tag.toNat_lt; omega)
    rw [addressed_indexed, plainAge, if_pos small,
      show pos+(tag::rest).length-rest.length = pos+1 by simp; omega]
    exact handler.ageResult (value := some tag.toNat) done next held dst found result
  | @upper tag top rest range =>
    obtain ⟨_, _, held, next, data, step⟩ := handler.ageTag code ready caller active hit
    have wide : ¬ tag.toNat < 64 := by omega
    rw [if_neg wide] at step
    obtain ⟨_, more, branch⟩ := code.more handler.move.image step data
    rw [if_pos range] at branch
    rw [addressed_indexed, plainAge, if_neg wide, if_pos range,
      show top.toNat.toUInt8.toNat = top.toNat from Nat.mod_eq_of_lt top.toNat_lt,
      show pos+(tag::top::rest).length-rest.length = pos+1+1 by simp; omega]
    exact handler.ageUpper code store done next held dst found more branch range
  | @word bs rest n arg =>
    obtain ⟨_, _, _, held, next, fields, _, step⟩ :=
      handler.ageSpecial code ready caller active hit (by decide) (by decide)
    rw [if_pos (show (255:UInt8).toNat = 255 by decide)] at step
    rw [addressed_indexed, plainAge, if_neg (by decide), if_neg (by decide), if_pos (by decide),
      show pos+((255:UInt8)::bs).length = pos+1+bs.length by simp; omega]
    exact handler.wordAge literal call.branch leaf done next held dst found fields step arg
  | @cursor bs more rest selector n first second nz binding =>
    obtain ⟨_, _, _, held, next, fields, _, step⟩ :=
      handler.ageSpecial code ready caller active hit (by decide) (by decide)
    rw [if_neg (show (248:UInt8).toNat ≠ 255 by decide),
      if_pos (show (248:UInt8).toNat = 248 by decide)] at step
    rw [show pos+((248:UInt8)::bs).length = pos+1+bs.length by simp; omega]
    exact handler.bankCursor layout linked call leaf apart done next held dst found fields step
      first second nz binding
  | @other tag rest wide single notWord notCursor =>
    obtain ⟨_, _, _, held, next, fields, value, step⟩ :=
      handler.ageSpecial code ready caller active hit wide single
    rw [if_neg notWord, if_neg notCursor] at step
    rw [show pos+(tag::rest).length-rest.length = pos+1 by simp; omega]
    exact handler.bankOther layout store ordinal reg done next held dst found fields step value
      wide single notWord

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
