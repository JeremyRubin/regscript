import WalkExecAllPathTake

/-! A PATH node selector has already been read from the instruction
  stream. Non-marker selectors enter rs_source directly without
  advancing either the argument reader or the witness cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start pc p q sib : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {pre node siblings rest xs ys : Bytes}
  {b preSel indexSel mode packed sel : UInt8} {index width size depth leaf : Nat}

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

theorem BaseHandler.hashSource {slot ret : Nat}
    (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (live : HashOp.Frame e.domain v t (e.start+265) m)
    (link : t 1 = address ret) (machine : t 10 = v 10) (byte : t 11 = sel.toNat)
    (dest : t 12 = HashOp.base v+slot) (inside : slot+16 ≤ 1224)
    (hit : Link.AtPC e.text e.domain s fuel sites.source t m) :
    match SourceOp.value st.registers st.banks k.ids.head? sel with
    | none => SourceOp.Back e.text e.domain s t ret 0 m
    | some xs =>
      ∃ a p, WriteState e lengths storage k pos rest st a work calls cursor ∧
        (∀ i, i < HashOp.base v+slot ∨ HashOp.base v+slot+16 ≤ i → a i = m i) ∧
        HashSpan e lengths storage st v a slot p xs ∧ SourceOp.Back e.text e.domain s t ret 1 a := by
  have entry := handler.ctrl.entry
  have image := handler.move.image
  have top := live.stack.top
  have fits := live.stack.fits 2
  have := abi.sp
  have validPC : address ret < 2^64 := by
    rw [← link]
    exact PolicyOp.Size.AtWord.fits hit live.stack.fits (fun i outside =>
      live.fixed i (by simp [volatile]; omega) (by omega) (by simp [HashOp.slots]; omega)) 1
  have target := machine.trans abi.machine
  have scratch : e.v 2-writerDepth ≤ t 12 ∧ t 12+16 ≤ e.v 2 := by omega
  have state := ready.state
  rw [handler.origin] at state
  have := handler.space.rom
  have read : PolicyRead e.v m m := fun _ _ _ => rfl
  have data := state.operandInputs (depth := writerDepth) entry handler.move.constants
    (handler.space.rom.imp (fun h => Nat.le_trans h (Nat.sub_le_sub_left
      (show writerDepth ≤ execStackDepth by decide) _)) And.left) read target scratch
  have input : SourceOp.Args t ret sel :=
    ⟨link, validPC, byte, by rw [target, entry.machine]; exact entry.room, by omega⟩
  have ordinal := ready.frames.ordinal ready.idle
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    have rejected := handler.ctrl.reads ready.cells read.range target scratch handler.move.select
      handler.access image hit input data
    rw [ordinal, value] at rejected
    exact rejected
  | some xs =>
    obtain ⟨ptr, ⟨_, r, held, one, back⟩, borrow, clear, pointer⟩ :=
      ready.cells.resolve entry handler.space handler.rom handler.arena handler.gap handler.endPtr
        (RangeWrites.refl _ _) ordinal value read.range target scratch handler.move.select
        handler.access image hit input data
    rw [target] at clear
    let a := SourceOp.output t ptr xs.length m
    have same (i : Nat) (away : i < HashOp.base v+slot ∨ HashOp.base v+slot+16 ≤ i) : a i = m i :=
      SourceOp.output.keep (by omega)
    have current := ready.scratch (z := a) entry handler.space handler.arena handler.origin
      (fun i outside => same i (by omega))
    have := borrow.room
    obtain ⟨address, len⟩ := SourceOp.output.fields (v := t) (m := m)
      (show ptr < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [dest] at address len
    have span : HashSpan e lengths storage st v a slot ptr xs :=
      ⟨address, len, borrow, ready.cells.sourceBound handler.arena _ _ _ value,
        handler.segmentValid ready.cells pointer clear, m, ready.cells, pointer⟩
    exact ⟨a, ptr, current, same, span, _, r, held, one, back⟩

private theorem BaseHandler.pathSource
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : PathNodeCode (loadLinked e.text 0) start sites.source take)
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : PathArgs e.domain v w (e.start+265) m index width size mode)
    (selector : w 11 = sel.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (start+104) w m) :
    PathRead e s lengths storage k pos rest v m work calls index width size mode 120 (start+309)
      ((SourceOp.value st.registers st.banks k.ids.head? sel).map fun xs => (xs, st)) := by
  have image := handler.move.image
  obtain ⟨t, live, link, machine, byte, dest, next⟩ := code.readSource image hit args selector
  have read := handler.hashSource abi ready live.toFrame link machine byte dest (by decide) next
  cases value : SourceOp.value st.registers st.banks k.ids.head? sel with
  | none =>
    rw [value] at read
    obtain ⟨_, _, held, zero, back⟩ := read
    exact handler.hashReject caller ready.kept
      (code.sourceCheck.rejectPath layout image back (live.keep held (fun _ _ _ => rfl)) zero)
  | some xs =>
    rw [value] at read
    obtain ⟨a, ptr, current, same, span, _, r, held, one, back⟩ := read
    exact ⟨r, a, ptr, cursor, _, current, fun i away _ => same i away,
      live.keep held (fun i lo _ => same i (by omega)), fun bad => False.elim ((by decide : (120:Nat) ≠ 104) bad),
      span.ptr, span.size, span.pathBytes handler, code.fromSource image back one⟩

theorem BaseHandler.readPathNode
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : PathNodeCode (loadLinked e.text 0) start sites.source take)
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (args : PathArgs e.domain v w (e.start+265) m index width size mode)
    (selector : w 11 = sel.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (if sel = 0xff then start+303 else start+104) w m) :
    PathRead e s lengths storage k pos rest v m work calls index width size mode 120 (start+309)
      (pathNode k.ids.head? sel size st) := by
  unfold pathNode
  split <;> rename_i marker
  · rw [if_pos marker] at hit
    have room : v 10+40 < 2^64 := by
      rw [abi.machine, handler.ctrl.entry.machine]
      have := handler.ctrl.entry.room
      omega
    obtain ⟨_, live, link, rd, amount, dest, next⟩ := code.stream handler.move.image hit args room
    exact handler.pathTake layout code.streamCheck caller abi ready live link rd amount dest
      (by decide) (by decide) (fun bad => False.elim ((by decide : (120:Nat) ≠ 104) bad)) next
  rw [if_neg marker] at hit
  exact handler.pathSource layout code caller abi ready args selector hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
