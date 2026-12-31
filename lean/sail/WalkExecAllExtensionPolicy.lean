import WalkExecAllExtensionEntry
import WalkExecMoveEntry
import WalkExecMoveRead

/-! The policy prefix consumes the selector before entering TXGET or
  TAPBRANCH. The first parameter is still at the reader position. -/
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

theorem BaseHandler.policyExtension
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Extended.Reader e.text e.start ext sites.byte take)
    (call : MoveCode e.text e.start sites.byte policy)
    (family : b.toNat/16 = 11) (op : PackedPolicy.extensionKind kind)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (kind::bs)
      st s a z work calls cursor w) :
    ∃ t u m, ExtensionEntry e lengths storage k (pos+2) bs b (dispatchState st)
      s a m (Batch.unitCost work) (calls+1) cursor (ext+Extended.destination kind) w t u := by
  have step := paid.op
  rw [handler.origin] at step
  have entry := handler.ctrl.entry
  obtain ⟨h, input⟩ := step.call.active step.args entry step.state.driver
  have head := Suspended.rest_after paid.before.head
  rw [head] at input
  have begin_ := step.hit
  rw [moveRoute family] at begin_
  obtain ⟨_, _, keep, frame, first⟩ := begin_
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  obtain ⟨mode, rd, _, dst, machine, _⟩ :=
    keep.fields h ne (no_extended (by rw [family]; decide) ff)
  have read := call.read.read call.leaf call.exit first frame h input
    (m := z) (fun _ _ _ => rfl) (by decide) (b := b) dst mode rd machine
  obtain ⟨_, q, c, live, same, data, out, dst, mode, machine, rd, hit⟩ := read
  obtain ⟨inner, branch⟩ := call.switch.loadKind code.exit_.image hit live h out
  rw [if_pos op] at branch
  let r := PackedPolicy.classify rv q kind.toNat
  have start := branch.then_tail code.exit_.image (by decide) (code.common.policy rv r)
  have held : Frame e.domain w (e.site+216) (Extended.policyArgs rv r) c := by
    unfold Extended.policyArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact inner
  have inputReg : rv.plus (r 18) 0 = w 12 := by
    change rv.plus (q 18) 0 = w 12
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have dest : rv.plus (r 9) 0 = b.toNat%16 := by
    change rv.plus (q 9) 0 = b.toNat%16
    rw [dst, Extended.lo_eq]; exact Nat.mod_eq_of_lt (by omega)
  have mem : rv.plus (r 19) 0 = w 10 := by
    change rv.plus (q 19) 0 = w 10
    rw [machine]; exact Nat.mod_eq_of_lt (h.fits 10)
  obtain ⟨n, u, active, low, done⟩ :=
    code.select code.route start held h data same inputReg (kind := kind) rfl dest
      (by omega) mode (.inr op)
  let t := Extended.callArgs (Extended.policyArgs rv r) (w 11) e.start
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
  exact ⟨t, u, _, current, caller, read, mem.trans step.call.machine,
    inputReg.trans step.call.reader, dest, active.inner, active.machine, low.trans dest.symm,
    active.table, active.reader.trans inputReg.symm, active.mode.trans step.call.execute, n, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
