import WalkExecAllShaCall
import ExecStreamResult

/-! A zero length rejects a malformed or exhausted saved state. Every successful return carries the complete result to the counter stores. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel ext pc : Nat}
  {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}
variable {sha update : Nat} {out : Bytes}

def StreamReturned (e : Main) (s : Cpu) (w t : Registers) (ext lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (st : State) (work : Work)
    (calls : UInt32) (cursor : Nat) (f : Fields) (raw : Bytes) (parts : List Bytes) :
    Option Bytes → Prop
  | none => e.result none s
  | some out => ∃ v z n, WriteState e lengths storage k pos rest st z work calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      StreamOutput e t v z f raw parts out ∧ Link.AtPC e.text e.domain s n (ext+488) v z

theorem BaseHandler.streamResume
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (finish : Stream.FinishCode (loadLinked e.text 0) ext sha writer)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (resume : Sha.Resume.Code (loadLinked e.text 0) sha update)
    (compress : Sha.Update.Code (loadLinked e.text 0) update)
    (bytes : e.bytes = rodata)
    (below : 0x1bbc0 ≤ e.v 2-execStackDepth)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (live : StreamCharged e t u m f ptr raw parts)
    (table : StreamTable e t m parts)
    (hit : Link.AtPC e.text e.domain s fuel (ext+468) u m) :
    Link.ThroughMemory e.text e.domain (fun back =>
      StreamReturned e back w t ext lengths storage k pos rest st work calls cursor f raw parts
        (Sha.result raw parts (streamFinal f) f.framed)) s := by
  have top := caller.inner.top.trans caller.args.sp
  have := live.frame.stack.top
  have image := handler.move.image
  obtain ⟨v, _, held, dst, abi, called⟩ := handler.streamCall finish bytes below ready caller live table hit
  have sp : v 2 = ExtensionOp.base t := (held 2 rfl).trans live.frame.sp
  refine (resume.run compress image called abi).map ?_
  rintro back ⟨n, r, z, exit, preserved, len, bound, value, same⟩
  have kept := held.trans preserved
  unfold Sha.base at same
  have after := ready.scratch handler.ctrl.entry handler.space handler.arena handler.origin
    (z := z) (fun i away => same i (by omega) (by omega))
  have saved := caller.keep (a := z) (fun i lo => same i (by omega) (by omega))
  have frame : ExtensionOp.Frame e.domain t (resumedRegs rv r) (e.start+144) z :=
    ((live.frame.put 1 (address (ext+486)) (by decide)).keep kept
      (fun i lo hi => same i (by omega) (by omega))).put 13 _ (.inl rfl)
  have step := finish.resumed rv r
  dsimp only at step
  rw [dst] at value
  cases ok : Sha.result raw parts (streamFinal f) f.framed with
  | none =>
    rw [ok] at len
    rw [if_pos (show r 10 = 0 from len)] at step
    have failed := exit.then_tail image (by decide) step
    exact handler.extensionReject layout saved (frame.put 10 _ (.inl rfl)) rfl
      (failed.then_tail image (by decide) (finish.failure rv _)) after.kept
  | some result =>
    rw [ok] at len value bound same
    change r 10 = result.length at len
    have size := Sha.result_size ok
    have pos : r 10 ≠ 0 ∧ r 10 < 2^64 := by split at size <;> omega
    rw [if_neg pos.1] at step
    refine ⟨_, _, _, after, saved, ?_, exit.then_tail image (by decide) step⟩
    refine ⟨frame, (kept 8 rfl).trans live.machine, (kept 9 rfl).trans live.dst,
      (kept 23 rfl).trans live.blocks, ?_, ?_, (Nat.mod_eq_of_lt pos.2).trans len, value⟩
    · change rv.signedKey (r 22) ≥ rv.signedKey 0 ↔ _
      rw [kept 22 rfl]; exact live.update
    exact (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans live.fields.output

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
