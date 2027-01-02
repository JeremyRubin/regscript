import WalkExecAllPathSource
import WalkExecAllChainModel
import ExecHashChainSeed

/-! CHAIN may retain a seed from the witness stream or an ordinary
  source. The zero-round write uses the same original span. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor fuel start p q : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs ys tags rest : Bytes}
  {b seed first stop packed count : UInt8}

structure ChainSeed (e : Main) (v : Registers) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  ptr : readLE m 8 (HashOp.base v+56) = p
  size : readLE m 8 (HashOp.base v+64) = xs.length
  borrow : SourceOp.Borrow e.domain m p xs
  valid : SegmentValid e p xs.length
  writer : ∀ u, WriterSource e u p xs

theorem ChainSeed.keep (span : ChainSeed e v m p xs)
    (slot : ∀ i, HashOp.base v+56 ≤ i → i < HashOp.base v+72 → a i = m i)
    (value : ∀ i, p ≤ i → i < p+xs.length → a i = m i) : ChainSeed e v a p xs :=
  ⟨(read_same 8 (HashOp.base v+56) fun i lo hi => slot i lo (by omega)).trans span.ptr,
    (read_same 8 (HashOp.base v+64) fun i lo hi => slot i (by omega) hi).trans span.size,
    span.borrow.keep value, span.valid, span.writer⟩

private theorem witnessValid (value : PathBytes e m p xs) (live : 0 < xs.length) :
    SegmentValid e p xs.length := by
  obtain ⟨frame, meter, _⟩ := value.outside p (by omega) (by omega)
  constructor
  · by_cases clear : p+xs.length ≤ e.v 2-execStackDepth ∨ e.v 2+10590 ≤ p
    · exact clear
    have := (value.outside (e.v 2-execStackDepth) (by omega) (by omega)).1
    omega
  right
  by_cases clear : p+xs.length ≤ e.v 10+16 ∨ e.v 10+24 ≤ p
  · exact clear
  have := (value.outside (e.v 10+16) (by omega) (by omega)).2.1
  omega

def chainSeed (ord : Option Nat) (sel packed : UInt8) (st : State) : Option (Bytes × State) :=
  (pathNode ord sel (1 + packed.toNat%32) st).bind fun (xs, after) =>
    if xs.length ≤ 32 then some (xs, after) else none

def SeedRead (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (v : Registers) (m : RAM) (work : Work) (calls : UInt32)
    (start : Nat) : Option (Bytes × State) → Prop
  | none => e.result none s
  | some (xs, after) =>
    ∃ t a p cursor fuel,
      WriteState e lengths storage k pos rest after a work calls cursor ∧
      PathSlotWrites e v 56 a m ∧ HashOp.Active e.domain v t (e.start+273) a ∧
      ChainSeed e v a p xs ∧ Link.AtPC e.text e.domain s fuel (start+253) t a

private theorem streamSize {n : Nat} {after : State}
    (hit : pathStream n st = some (xs, after)) : xs.length = n := by
  simp only [pathStream, Wire.span] at hit
  split at hit <;> try contradiction
  next len =>
    cases hit
    exact len

theorem BaseHandler.readChainSeed
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take start)
    (caller : SliceCaller e v (e.start+273) b m) (abi : BaseArgs e.v v e.start b)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (live : HashOp.Active e.domain v u (e.start+273) m)
    (sel : rv.mask (u 10) 255 = seed.toNat)
    (field : readLE m 1 (HashOp.base v+112) = packed.toNat)
    (hit : Link.AtPC e.text e.domain s fuel (if seed = 255 then sites.hash+245 else sites.hash+122) u m) :
    SeedRead e s lengths storage k pos rest v m work calls sites.hash
      (chainSeed k.ids.head? seed packed st) := by
  have image := handler.move.image
  have entry := handler.ctrl.entry
  have := entry.top
  have := entry.high
  have := entry.machine
  have := entry.room
  have := abi.sp
  have args := code.selectSeed image hit live sel field (by rw [abi.machine]; omega)
  unfold chainSeed pathNode
  split <;> rename_i marker
  · rw [if_pos marker] at args
    obtain ⟨_, t, frame, link, rd, amount, dest, next⟩ := args
    have read := handler.hashTake layout code.streamCheck caller abi ready frame.toFrame
      link rd amount dest (by decide) (by decide) next
    change SeedRead _ _ _ _ _ _ _ _ _ _ _ _
      ((pathStream (1 + packed.toNat%32) st).bind _)
    cases taken : pathStream (1 + packed.toNat%32) st with
    | none => rw [taken] at read; exact read
    | some pair =>
      obtain ⟨xs, after⟩ := pair
      rw [taken] at read
      obtain ⟨r, a, p, nextCursor, n, current, writes, held, ptr, len, bytes, done⟩ := read
      have := streamSize taken
      simp only [Option.bind_some, if_pos (show xs.length ≤ 32 by omega)]
      exact ⟨r, a, p, nextCursor, n, current, writes,
        frame.keep held (fun i lo hi => writes i (by omega) (by omega)),
        ⟨ptr, len, bytes.borrow, witnessValid bytes (by omega), bytes.writer⟩, done⟩
  rw [if_neg marker] at args
  obtain ⟨_, t, frame, link, machine, byte, dest, next⟩ := args
  have read := handler.hashSource abi ready frame.toFrame link machine byte dest (by decide) next
  cases selected : SourceOp.value st.registers st.banks k.ids.head? seed with
  | none =>
    rw [selected] at read
    obtain ⟨_, _, held, zero, back⟩ := read
    exact handler.hashReject caller ready.kept
      (code.seedMissing layout image back (frame.keep held (fun _ _ _ => rfl)) zero)
  | some xs =>
    rw [selected] at read
    obtain ⟨a, p, current, same, span, _, r, held, one, back⟩ := read
    have writes : PathSlotWrites e v 56 a m := fun i apart _ => same i apart
    have bound := code.seedSize layout image back
      (frame.keep held (fun i lo _ => same i (by omega))) one span.size
    simp only [Option.map_some, Option.bind_some]
    split <;> rename_i valid
    · rw [if_pos valid] at bound
      obtain ⟨n, w, running, result⟩ := bound
      exact ⟨w, a, p, cursor, n, current, writes, running,
        ⟨span.ptr, span.size, span.borrow, span.valid, (span.pathBytes handler).writer⟩, result⟩
    rw [if_neg valid] at bound
    exact handler.hashReject
      (caller.keep (writes.spills abi entry handler.space.room (by decide))) current.kept bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
