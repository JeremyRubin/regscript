import WalkExecAllPathAddress

/-! Tie the pointer and stream paths together at the parent-count
  check. The sibling span is read in full before any fee is charged. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start pc p q sib : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {pre node siblings rest xs ys : Bytes}
  {b preSel indexSel mode packed sel : UInt8} {index width size depth leaf : Nat}

def pathInputs (ord : Option Nat) (preSel indexSel mode sel : UInt8) (width size : Nat)
    (st : State) : Option (Bytes × Nat × Bytes × Bytes × State) :=
  (pathAddress ord preSel indexSel width st).bind fun (pre, index) =>
    (pathNode ord sel size st).bind fun (node, after) =>
      if node.length = size then
        (pathStream (mode.toNat%128*size) after).map fun (siblings, post) =>
          (pre, index, node, siblings, post)
      else none

theorem pathResult.inputs (ctx : VM.Context) (ord : Option Nat) (b preSel indexSel mode packed sel : UInt8)
    (st : State) :
    let width := 1+packed.toNat/32
    let size := 1+packed.toNat%32
    pathResult ctx ord b preSel indexSel mode packed sel st =
      (pathInputs ord preSel indexSel mode sel width size st).bind
        fun (pre, index, node, siblings, after) =>
          pathCharge ctx b pre width size index (mode.toNat%128) (mode.toNat/128) node siblings after := by
  dsimp only [pathResult, pathInputs, pathAddress]
  cases SourceOp.value st.registers st.banks ord preSel with
  | none => rfl
  | some pre =>
    cases SourceOp.value st.registers st.banks ord indexSel with
    | none => rfl
    | some encoded =>
      simp only [Option.bind_some]
      split
      · split
        · simp only [Option.bind_some]
          cases pathNode ord sel (1+packed.toNat%32) st with
          | none => rfl
          | some value =>
            obtain ⟨node, after⟩ := value
            simp only [Option.bind_some]
            split
            · unfold pathStream
              cases Wire.span (mode.toNat%128*(1+packed.toNat%32)) after.stream <;> rfl
            rfl
        rfl
      rfl

def PathInputs (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (work : Work) (calls : UInt32) (start : Nat)
    (mode : UInt8) (width size : Nat) : Option (Bytes × Nat × Bytes × Bytes × State) → Prop
  | none => e.result none s
  | some (pre, index, node, siblings, st) =>
    ∃ v w m cursor fuel p q sib,
      SliceCaller e v (e.start+273) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      PathArgs e.domain v w (e.start+273) m index width size mode ∧
      w 20 = mode.toNat%128 ∧ index < 256^width ∧ pre.length ≤ 520 ∧
      node.length = size ∧ siblings.length = mode.toNat%128*size ∧
      readLE m 8 (HashOp.base v+1224) = p ∧ readLE m 8 (HashOp.base v+1232) = pre.length ∧
      readLE m 8 (HashOp.base v+128) = q ∧ readLE m 8 (HashOp.base v+136) = size ∧
      readLE m 8 (HashOp.base v+112) = sib ∧ PathBytes e m p pre ∧
      (p+pre.length ≤ HashOp.base v ∨ v 2 ≤ p) ∧ PathBytes e m q node ∧
      PathBytes e m sib siblings ∧ Link.AtPC e.text e.domain s fuel (start+375) w m

private theorem pathStream.sizeOfSpan {n : Nat} {after : State}
    (read : pathStream n st = some (xs, after)) : xs.length = n := by
  unfold pathStream Wire.span at read
  dsimp only at read
  split at read
  · cases read; assumption
  contradiction

theorem BaseHandler.readPathInputs
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (code : PathNodeCode (loadLinked e.text 0) start sites.source take)
    (bound : size ≤ 32)
    (address : PathAddress e s lengths storage k pos rest b st work calls cursor start mode sel width size
      (pathAddress k.ids.head? preSel indexSel width st)) :
    PathInputs e s lengths storage k pos rest b work calls start mode width size
      (pathInputs k.ids.head? preSel indexSel mode sel width size st) := by
  unfold pathInputs
  cases found : pathAddress k.ids.head? preSel indexSel width st with
  | none => rw [found] at address; exact address
  | some pair =>
    obtain ⟨pre, index⟩ := pair
    rw [found] at address
    obtain ⟨v, w, m, p, _, caller, abi, ready, args, valid, selector, span, hit⟩ := address
    simp only [Option.bind_some]
    have entry := handler.ctrl.entry
    have read := handler.readPathNode layout code caller abi ready args selector hit
    cases value : pathNode k.ids.head? sel size st with
    | none => rw [value] at read; exact read
    | some pair =>
      obtain ⟨node, after⟩ := pair
      rw [value] at read
      obtain ⟨t, a, q, _, _, current, first, live, _, ptr, len, seed, step⟩ := read
      have saved := caller.keep (first.spills abi entry handler.space.room (by decide))
      have room : v 10+40 < 2^64 := by
        rw [abi.machine, entry.machine]
        have := entry.room
        omega
      have load := code.siblings layout handler.move.image step live len room bound
      simp only [Option.bind_some]
      split
      · rename_i fits
        rw [if_pos fits] at load
        obtain ⟨_, frame, link, rd, amount, dest, levels, call⟩ := load
        have result := handler.pathTake layout code.siblingCheck saved abi current frame link rd amount
          dest (by decide) (by decide) (fun _ => levels) call
        cases taken : pathStream (mode.toNat%128*size) after with
        | none => rw [taken] at result; exact result
        | some pair =>
          obtain ⟨siblings, post⟩ := pair
          rw [taken] at result
          obtain ⟨u, z, sib, next, _, final, last, entered, depth, sibPtr, _, bytes, reached⟩ := result
          have := abi.sp
          have := span.valid.1
          refine ⟨v, u, z, next, _, p, q, sib,
            saved.keep (last.spills abi entry handler.space.room (by decide)), abi, final, entered,
            depth rfl, valid, span.small, fits, pathStream.sizeOfSpan taken,
            last.word abi entry (by decide) (by decide)
              (first.word abi entry (by decide) (by decide) span.ptr),
            last.word abi entry (by decide) (by decide)
              (first.word abi entry (by decide) (by decide) span.size),
            last.word abi entry (by decide) (by decide) ptr,
            last.word abi entry (by decide) (by decide) (len.trans fits), sibPtr,
            last.bytes abi (by decide) (first.bytes abi (by decide) (span.pathBytes handler)),
            by unfold HashOp.base; omega, last.bytes abi (by decide) seed, bytes, reached⟩
      rename_i invalid
      rw [if_neg invalid] at load
      exact handler.hashReject saved current.kept load

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
