import WalkExecAllSegmentCursor
import WalkExecAllChainSeed
import ExecHashChainDigit
import ExecHashChainLookup

/-! Both index modes resolve an ordinary source. A loop-indexed read
  checks the ordinal before loading one byte and releasing the borrow. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start p q : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs ys tags rest : Bytes}
  {b seed first stop packed count : UInt8}

def chainIndex (ord : Option Nat) (sel : UInt8) (st : State) : Option Nat :=
  (chainStart ord sel st).bind fun ys =>
    if ys.length ≤ 8 then some (VM.unsigned ys) else none

def IndexRead (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (v : Registers) (m : RAM) (work : Work) (calls : UInt32) (cursor : Nat)
    (st : State) (start : Nat) : Option Nat → Prop
  | none => e.result none s
  | some index =>
    ∃ t a fuel,
      WriteState e lengths storage k pos rest st a work calls cursor ∧
      (∀ i, i < HashOp.base v+1208 ∨ HashOp.base v+1224 ≤ i → a i = m i) ∧
      HashOp.Active e.domain v t (e.start+265) a ∧ t 19 = index ∧
      Link.AtPC e.text e.domain s fuel (start+239) t a

variable (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)

include handler

private theorem BaseHandler.indexedByte
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take sites.segments)
    (external : readLE e.initial 8 e.workspace = 0)
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (live : HashOp.Active e.domain v u (e.start+265) m)
    (selector : u 11 = (first - 0x31).toNat) (range : 0x31 ≤ first ∧ first ≤ 0x3f)
    (hit : Link.AtPC e.text e.domain s fuel (sites.hash+202) u m) :
    IndexRead e s lengths storage k pos rest v m work calls cursor st sites.hash
      (chainIndex k.ids.head? first st) := by
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := abi.sp
  have machine := abi.machine.trans entry.machine
  have ordinal := ready.frames.ordinal ready.idle
  unfold currentOrdinal at ordinal
  rw [← abi.machine] at ordinal
  have indexed := code.readIndexed layout image hit live selector (by omega)
    (fun i lo hi => entry.mapped i (by omega) (by omega))
  unfold chainIndex chainStart
  rw [if_pos range]
  split at indexed <;> rename_i loop
  · rw [if_pos loop] at ordinal
    rw [← ordinal]
    exact handler.hashReject caller ready.kept indexed
  rw [if_neg loop] at ordinal
  obtain ⟨t, frame, link, mach, byte, dest, call⟩ := indexed
  have read := handler.hashSource abi ready frame.toFrame link mach byte dest (by decide) call
  rw [← ordinal] at read ⊢
  let i := readLE m 1 (v 10+64)
  simp only [Option.bind_some]
  cases selected : SourceOp.value st.registers st.banks (some i) (first - 0x31) with
  | none =>
    rw [selected] at read
    obtain ⟨_, _, held, zero, back⟩ := read
    exact handler.hashReject caller ready.kept
      (code.indexedCheck.reject layout image back (frame.keep held (fun _ _ _ => rfl)) zero)
  | some xs =>
    rw [selected] at read
    obtain ⟨a, p, current, same, span, _, r, held, one, back⟩ := read
    have writes : PathSlotWrites e v 1208 a m := fun j apart _ => same j apart
    have ord : readLE a 1 (v 10+64) = i :=
      read_same _ _ fun j lo hi => same j (by unfold HashOp.base; omega)
    have ptr : readLE a 8 (v 10) = e.workspace := by
      rw [abi.machine]; exact current.cells.regs.fields.pointer
    have := handler.endPtr
    have lookup := code.lookupDigit layout image (code.indexedCheck.pass image back one)
      (frame.keep held (fun j lo _ => same j (by omega)))
      (by omega) (fun j lo hi => entry.mapped j (by omega) (by omega)) ptr
      (by omega) (fun j lo hi => handler.arena.mapped j lo (by unfold workspaceSize; omega))
      (handler.residentReads external current) ord span.ptr span.size span.borrow
    simp only [Option.bind_some]
    cases found : xs[i]? with
    | none =>
      rw [found] at lookup
      exact handler.hashReject
        (caller.keep (writes.spills abi entry handler.space.room (by decide))) current.kept lookup
    | some byte =>
      rw [found] at lookup
      obtain ⟨n, u, active, value, next⟩ := lookup
      simp only [Option.map_some, Option.bind_some, List.length_cons, List.length_nil,
        if_pos (by decide : 0+1 ≤ 8), show VM.unsigned [byte] = byte.toNat by simp [VM.unsigned]]
      exact ⟨u, a, n, current, same, active, value, next⟩

theorem BaseHandler.readChainIndex
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take sites.segments)
    (external : readLE e.initial 8 e.workspace = 0)
    (caller : SliceCaller e v (e.start+265) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (live : HashOp.Active e.domain v u (e.start+265) m)
    (sel : readLE m 1 (HashOp.base v+80) = first.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (sites.hash+197) u m) :
    IndexRead e s lengths storage k pos rest v m work calls cursor st sites.hash
      (chainIndex k.ids.head? first st) := by
  have image := handler.move.image
  have digit := code.selectDigit image hit live sel
  split at digit <;> rename_i range
  · obtain ⟨t, frame, selector, call⟩ := digit
    exact handler.indexedByte layout code external caller abi ready frame selector range call
  obtain ⟨t, frame, link, mach, byte, dest, call⟩ := digit
  have read := handler.hashSource abi ready frame.toFrame link mach byte dest (by decide) call
  unfold chainIndex chainStart
  rw [if_neg range]
  cases selected : SourceOp.value st.registers st.banks k.ids.head? first with
  | none =>
    rw [selected] at read
    obtain ⟨_, _, held, zero, back⟩ := read
    exact handler.hashReject caller ready.kept
      (code.plainCheck.reject layout image back (frame.keep held (fun _ _ _ => rfl)) zero)
  | some xs =>
    rw [selected] at read
    obtain ⟨a, p, current, same, span, _, r, held, one, back⟩ := read
    have writes : PathSlotWrites e v 1208 a m := fun j apart _ => same j apart
    have index := code.index.run layout image (code.plainCheck.pass image back one)
      (frame.keep held (fun j lo _ => same j (by omega))) (by decide) span.ptr span.size span.borrow
    simp only [Option.bind_some]
    split <;> rename_i short
    · rw [if_pos short] at index
      obtain ⟨n, u, active, value, next⟩ := index
      exact ⟨u, a, n, current, same, active, value, next⟩
    rw [if_neg short] at index
    exact handler.hashReject
      (caller.keep (writes.spills abi handler.ctrl.entry handler.space.room (by decide))) current.kept index

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
