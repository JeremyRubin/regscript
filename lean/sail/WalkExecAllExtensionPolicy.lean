import WalkExtendedTxPrefix
import WalkExecAllExtensionEntry
import WalkExecMoveEntry
import WalkExecMoveRead

/-! TAPBRANCH and TXGET consume distinct family prefixes. Both reach
  the same call site with the selector in the third argument register. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {b kind : UInt8} {work : Work} {calls : UInt32} {bs args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
  {effects : ReleaseControl.Effects State} {defs : List Routine}

def ExtensionPrefix (text : List Nat) (start : Nat) (b kind : UInt8) : Prop :=
  ∀ {domain s w pc p len bs z},
    AtHandler text domain s start pc w (fetched w p len b (kind::bs)) z (WalkBatch.handler b) →
    Caller domain w pc p len → OperandReader (w 12) p len z (kind::bs) →
    (b::kind::bs).length ≤ len →
    ∃ n r c, Frame domain w pc r c ∧ Outside w c z ∧ OperandReader (w 12) p len c bs ∧
      r 8 = w 11 ∧ r 10 = w 10 ∧ r 11 = w 12 ∧ r 12 = kind.toNat ∧ r 13 = b.toNat%16 ∧
      Link.AtPC text domain s n (start+151) r c

theorem txPrefix (code : Extended.Reader e.text e.start ext sites.byte take)
    (unary : Unary.Code (loadLinked e.text 0) e.start)
    (family : b.toNat/16 = 13) (row : hi kind = 4) :
    ExtensionPrefix e.text e.start b kind := by
  intro domain s w pc p len bs z hit h input room
  have image := code.exit_.image
  have peek := unary.peek image family hit h input room
  have packed : 47 < kind.toNat :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      hi x = 4 → 47 < x.toNat by decide +kernel) kind.toFin row
  exact Extended.txArgs unary image row (unary.consume image peek h input room packed) h

theorem tapPrefix (code : Extended.Reader e.text e.start ext sites.byte take)
    (call : MoveCode e.text e.start sites.byte policy) (family : b.toNat/16 = 11) :
    ExtensionPrefix e.text e.start b 0x32 := by
  intro domain s w pc p len bs z begin_ h input _room
  rw [moveRoute family] at begin_
  obtain ⟨_, _, keep, frame, first⟩ := begin_
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  obtain ⟨mode, rd, _, dst, machine, _⟩ :=
    keep.fields h ne (no_extended (by rw [family]; decide) ff)
  have read := call.read.read call.leaf call.exit first frame h input
    (m := z) (fun _ _ _ => rfl) (by decide) (b := b) dst mode rd machine
  obtain ⟨_, q, c, live, same, data, out, dst, mode, machine, rd, hit⟩ := read
  have branch := call.switch.loadKind code.exit_.image hit live h out dst mode machine rd
  rw [if_pos (by decide : PackedPolicy.extensionKind 0x32)] at branch
  obtain ⟨_, r, inner, arg, branch⟩ := branch
  have start := branch.then_tail code.exit_.image (by decide) (code.common.policy rv r)
  have held : Frame domain w pc (Extended.policyArgs rv r) c := by
    unfold Extended.policyArgs
    iterate 2 refine Frame.write ?_ _ _ (by decide)
    exact inner.toFrame
  have inputReg : rv.plus (r 9) 0 = w 12 := by
    rw [inner.rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  exact ⟨_, _, c, held, same, data, inner.flag, arg, inputReg, rfl,
    inner.dst.trans (Extended.lo_eq b), start⟩

theorem BaseHandler.prefixedExtension
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Extended.Reader e.text e.start ext sites.byte take)
    (prepared : ExtensionPrefix e.text e.start b kind) (op : hi kind = 4 ∨ kind = 0x32)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::bs)
      st s a z work calls cursor w) :
    ∃ t u m, u 12 = kind.toNat ∧ ExtensionEntry e lengths storage k (pos+2) bs b (dispatchState st)
      s a m (Batch.unitCost work) (calls+1) cursor (ext+Extended.destination kind) w t u := by
  have step := paid.op
  rw [handler.origin] at step
  have entry := handler.ctrl.entry
  obtain ⟨h, input⟩ := step.call.active step.args entry step.state.driver
  have head := Suspended.rest_after paid.before.head
  rw [head] at input
  obtain ⟨_, r, c, held, same, data, mode, mem, inputReg, tag, dest, start⟩ :=
    prepared step.hit h input (Nat.le_add_left _ pos)
  obtain ⟨n, u, active, low, out, done⟩ :=
    code.select code.route start held h data same inputReg tag dest (by omega) mode (.inr op)
  let t := Extended.callArgs r (w 11) e.start
  obtain ⟨caller, writes, state, _⟩ := step.afterKind entry handler.space head h
    active.away active.input active.outer mem inputReg
  rw [Scope.afterByte paid.before.head] at state head
  rw [Scope.afterByte head, ← handler.origin] at state
  have before := writes.before.trans paid.writes
  have read : ReadStep e.v (ExtensionOp.saved t c) a :=
    fun i low p f => before i (by omega) p f
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  rw [← free] at state
  have current := paid.writeState (args := [kind]) (rest := bs)
    entry handler.space handler.arena (Nat.zero_le _) read state
  rw [free] at current
  exact ⟨t, u, _, out, current, caller, read, mem.trans step.call.machine,
    inputReg.trans step.call.reader, dest, active.inner, active.machine, low.trans dest.symm,
    active.table, active.reader.trans inputReg.symm, active.mode.trans step.call.execute, n, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
