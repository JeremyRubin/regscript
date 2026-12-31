import WalkExecAllShaSource
import WalkExecAllExtensionExit

/-! Resolve a saved state once, before any vector operand may pop a bank. -/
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
variable {f : Fields} {xs : Bytes} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments ptr : Nat}

def streamSource (st : State) (ord : Option Nat) (f : Fields) : Option Bytes :=
  if f.state = 32 then some (encode initial) else do
    let raw ← SourceOp.value st.registers st.banks ord f.state
    if 40 ≤ raw.length ∧ raw.length ≤ 103 then some raw else none

structure StreamSpan (e : Main) (t : Registers) (m : RAM) (ptr : Nat) (xs : Bytes) : Prop where
  address : readLE m 8 (ExtensionOp.base t+1216) = ptr
  size : readLE m 8 (ExtensionOp.base t+1224) = xs.length
  value : SourceOp.Borrow e.domain m ptr xs
  valid : SegmentValid e ptr xs.length
  bounds : 40 ≤ xs.length ∧ xs.length ≤ 103

def Resolved (e : Main) (s : Cpu) (w t : Registers) (ext lengths storage : Nat)
    (k : Scope) (pos : Nat) (rest : Bytes) (st : State) (work : Work) (calls : UInt32)
    (cursor : Nat) (f : Fields) : Option Bytes → Prop
  | none => e.result none s
  | some xs => ∃ z v n ptr, WriteState e lengths storage k pos rest st z work calls cursor ∧
      WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner ∧
      StreamFrame e.domain t v (e.start+144) z f ∧ v 10 = f.count ∧ StreamSpan e t z ptr xs ∧
      Link.AtPC e.text e.domain s n (ext+235) v z

theorem BaseHandler.streamExplicit
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.SourceCode (loadLinked e.text 0) ext sites.source segments)
    (layout : ExtensionOp.Layout (loadLinked e.text 0) ext)
    (back : address (ext+227) < 2^64)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (caller : WalkCaller e.domain e.v w t e.caller e.pc m e.site e.owner)
    (machine : t 10 = e.v 10)
    (frame : StreamFrame e.domain t u (e.start+144) m f)
    (hit : Link.AtPC e.text e.domain s fuel (ext+223) u m)
    (tag : u 11 = f.state.toNat) (explicit : f.state ≠ 32) :
    Resolved e s w t ext lengths storage k pos rest st work calls cursor f
      (streamSource st k.ids.head? f) := by
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := frame.stack.fits 2
  have image := handler.move.image
  have sp := caller.inner.top.trans caller.args.sp
  have := frame.stack.top
  obtain ⟨v, _, live, link, mac, sel, dest, next⟩ := frame.select code image hit tag
  have target := mac.trans machine
  have inside : e.v 2-writerDepth ≤ v 12 ∧ v 12+16 ≤ e.v 2 := by omega
  have state := ready.state
  rw [handler.origin] at state
  have := handler.space.rom
  have data := state.operandInputs entry handler.move.constants (by omega)
    (a := m) (fun _ _ _ => rfl) target inside
  have abi : SourceOp.Args v (ext+227) f.state :=
    ⟨link, back, sel, by rw [target, entry.machine]; exact entry.room, by omega⟩
  have same := RangeWrites.refl e.v m
  have ordinal := ready.frames.ordinal ready.idle
  rw [streamSource, if_neg explicit]
  cases value : SourceOp.value st.registers st.banks k.ids.head? f.state with
  | none =>
    have missing := handler.ctrl.reads ready.cells same target inside handler.move.select
      handler.access image next abi data
    rw [ordinal, value] at missing
    obtain ⟨n, r, held, zero, done⟩ := missing
    obtain ⟨_, _, failed, status, exit⟩ :=
      (live.keep held (fun _ _ _ => rfl)).absent code image done zero
    exact handler.extensionReject layout caller failed.toFrame status exit ready.kept
  | some raw =>
    obtain ⟨p, ⟨n, r, held, one, done⟩, borrow, clear, pointer⟩ := ready.cells.resolve entry
      handler.space handler.rom handler.arena handler.gap handler.endPtr same ordinal value same
      target inside handler.move.select handler.access image next abi data
    rw [target] at clear
    have := borrow.room
    obtain ⟨address, size⟩ := SourceOp.output.fields (v := v) (m := m)
      (show p < 2^64 by omega) (show raw.length < 2^64 by omega)
    rw [dest] at address size
    let z := SourceOp.output v p raw.length m
    have current := ready.scratch (z := z) entry handler.space handler.arena handler.origin
      (fun i away => SourceOp.output.keep (by omega))
    have saved := caller.keep (a := z) (fun i lo => SourceOp.output.keep (by omega))
    have resume := live.keep (a := z) held (fun i lo hi => SourceOp.output.keep (by omega))
    have checked := resume.loaded code image done one size (ready.cells.sourceBound handler.arena _ _ _ value)
    simp only [bind, Option.bind]
    split at checked
    · rename_i valid
      rw [if_pos valid]
      obtain ⟨_, _, ok, count, exit⟩ := checked
      exact ⟨_, _, _, _, current, saved, ok, count,
        ⟨address, size, borrow, handler.segmentValid ready.cells pointer clear, valid⟩, exit⟩
    rename_i invalid
    rw [if_neg invalid]
    obtain ⟨_, _, failed, status, exit⟩ := checked
    exact handler.extensionReject layout saved failed.toFrame status exit current.kept

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
