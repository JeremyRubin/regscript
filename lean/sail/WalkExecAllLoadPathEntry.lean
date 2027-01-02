import WalkExecAllExtensionByte
import WalkExecAllSegmentInput
import ExecExtensionLoadPathCode
import WalkExecAllArithModel

/-! Read the destination bank and the numeric input selector before
  fetching a path. A failed numeric read returns directly through the
  common extension epilogue. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

variable {id sel : UInt8}

theorem ExtensionEntry.pathId
    (h : ExtensionEntry e lengths storage k pos (id::rest) b st s a m work calls cursor
      (ext+145) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte)
    (code : ExtensionOp.LoadPath.Code (loadLinked e.text 0) ext sites.byte word) :
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor (ext+344)
      w t q ∧ readLE z 1 (ExtensionOp.base t+3288) = id.toNat := by
  obtain ⟨_, hit⟩ := h.hit
  have mode := simple.path u
  rw [if_pos h.execute] at mode
  have image := handler.move.image
  have first := hit.then_tail image (by decide) mode
  have setup := first.then_tail image (by decide) (code.id rv u)
  have next := setup.then_tail image (by decide) (RV64.Replay.direct_call code.read _)
  have := h.frame.stack.top
  have := h.frame.stack.fits 2
  refine h.field handler (by decide) ?_ (ret := ext+343) rfl ?_ ?_ next ?_
  · intro i quiet
    have ne₁ : i ≠ 10 := by rintro rfl; contradiction
    have ne₂ : i ≠ 11 := by rintro rfl; contradiction
    simp only [ExtensionOp.LoadPath.args, put, if_neg ne₁, if_neg ne₂, if_pos]
  · change rv.plus (u 18) 0 = _
    rw [h.rd]; exact Nat.mod_eq_of_lt (h.frame.stack.fits 11)
  · change rv.plus (rv.plus (u 2) 2047) 1241 = _
    rw [h.frame.sp, show rv.plus (ExtensionOp.base t) 2047 = ExtensionOp.base t+2047
      from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  intro r ok
  rw [code.valid, ok, if_neg (by decide)]

theorem ExtensionEntry.pathIndex
    (h : ExtensionEntry e lengths storage k pos (sel::rest) b st s a m work calls cursor
      (ext+344) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ExtensionOp.LoadPath.Code (loadLinked e.text 0) ext sites.byte word)
    (resolve : ExtensionOp.Word.Code (loadLinked e.text 0) word sites.byte sites.source)
    (back : address (word+17) < 2^64)
    (bank : readLE m 1 (ExtensionOp.base t+3288) = id.toNat) :
    let found := number st k.ids.head? sel
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor
      (if found.isSome then ext+350 else ext+518) w t q ∧ q 10 = found.isSome.toNat ∧
      readLE z 1 (ExtensionOp.base t+3288) = id.toNat ∧
      ∀ x, found = some x → readLE z 8 (ExtensionOp.base t+192) = x.toNat := by
  intro found
  obtain ⟨cost, hit⟩ := h.hit
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have sp := h.caller.inner.top.trans h.caller.args.sp
  have := h.frame.stack.top
  have := h.frame.stack.fits 2
  have := h.reader
  have := handler.space.wire
  have := handler.space.room
  have := entry.machine
  have := entry.room
  have := h.machine
  have endPC : e.activation.origin e.dir + (pos+(sel::rest).length) ≤ e.program.length :=
    h.ready.state.driver.bounds.2
  have setup := code.index rv u
  rw [h.frame.sp, h.state, h.rd,
    show rv.plus (ExtensionOp.base t) 192 = ExtensionOp.base t+192 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (t 10) 0 = t 10 from Nat.mod_eq_of_lt (h.frame.stack.fits 10),
    show rv.plus (t 11) 0 = t 11 from Nat.mod_eq_of_lt (h.frame.stack.fits 11)] at setup
  let v := put (put (put (put u 12 (ExtensionOp.base t+192)) 10 (t 10)) 11 (t 11))
    1 (address (ext+349))
  have call : Link.AtPC e.text e.domain s (cost+3+2) word v m :=
    (hit.then_tail image (by decide) setup).then_tail image (by decide)
      (RV64.Replay.direct_call code.operand _)
  have frame : ExtensionOp.Frame e.domain t v (e.start+144) m := by
    unfold v
    iterate 4 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
    exact h.frame
  obtain ⟨header, wire, input⟩ := h.ready.segmentRead entry h.reader
  have words := handler.extensionWords (lo := ExtensionOp.base t-48) (hi := t 2)
    resolve back h.ready h.machine h.reader (by omega) (by omega)
  have source : ExtensionOp.Input e.domain (ExtensionOp.base t-48) (t 2) (t 10) (t 11)
      (e.caller 11+e.activation.origin e.dir) (pos+(sel::rest).length) :=
    ⟨by omega, header, wire, by omega, by omega⟩
  have := frame.sp
  have dst : v 12 = ExtensionOp.base t+192 := rfl
  obtain ⟨n, q, z, fixed, status, done, next, value, same, away⟩ :=
    words.run image call source .refl input (pc := ext+349) rfl rfl rfl (by rw [frame.sp]; omega)
      (by rw [frame.sp,dst]; omega) (by rw [dst]; omega)
      (fun i lo hi => handler.segmentMapped i (by unfold ExtensionOp.Word.base at *; omega)
        (by unfold ExtensionOp.Word.base at *; omega))
      (fun i lo hi => h.frame.stack.mapped i (by omega) (by omega))
  change q 10 = found.isSome.toNat at status
  have test := code.ok q
  rw [status] at test
  have finish : Link.AtPC e.text e.domain s (n+1)
      (if found.isSome then ext+350 else ext+518) q z := by
    cases live : found.isSome <;> rw [live] at test
    · rw [if_pos (by decide)] at test; exact done.then_tail image (by decide) test
    rw [if_neg (by decide)] at test; exact done.then_tail image (by decide) test
  have read : ExtensionOp.Unchanged (e.v 2-writerDepth) (e.v 2) (e.v 2+10088) z m :=
    fun i area rel => same i (by omega) (by omega)
  have current := h.ready.extensionAdvance (args := [sel]) (rest := rest) handler read
    (by have p := next.pos; rw [h.reader,List.length_cons] at p; rw [p]; simp only [List.length_cons, List.length_nil]; omega)
  have keep (i : Nat) (lo : ExtensionOp.base t+3288 ≤ i) (hi : i < t 2) : z i = m i := by
    exact away i (.inr (by rw [frame.sp]; omega)) (by omega) (by omega)
  exact ⟨q,z,⟨current,h.caller.keep (fun i live => same i (by omega) (by omega)),
    fun i area rel fee => (read i area rel).trans (h.before i area rel fee),
    h.machine,h.reader,h.dst,frame.keep fixed (fun i lo hi => keep i (by omega) hi),
    (fixed 8 rfl).trans h.state,(fixed 9 rfl).trans h.dest,(fixed 20 rfl).trans h.table,
    (fixed 18 rfl).trans h.rd,(fixed 19 rfl).trans h.execute,_,finish⟩,
    status,(read_same _ _ (fun i lo hi => keep i lo (by omega))).trans bank,value⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
