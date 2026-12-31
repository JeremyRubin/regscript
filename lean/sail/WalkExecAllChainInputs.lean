import WalkExecAllChainDigit
import WalkExecAllChainHeader

/-! The seed remains borrowed while the digit source is read and
  checked. Direct witness seeds carry an updated stream cursor. -/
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

def resolveChain (ord : Option Nat) (seed first packed : UInt8) (st : State) :=
  (chainSeed ord seed packed st).bind fun (xs, after) =>
    (chainIndex ord first after).map fun idx => (xs, idx, after)

def ChainOperands (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope)
    (pos : Nat) (tail : Bytes) (b stop packed : UInt8) (work : Work) (calls : UInt32)
    (start : Nat) : Option (Bytes × Nat × State) → Prop
  | none => e.result none s
  | some (xs, idx, st) =>
    ∃ v u h p cursor n, SliceCaller e v (e.start+258) b h ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos tail st h work calls cursor ∧
      HashOp.Active e.domain v u (e.start+258) h ∧ u 19 = idx ∧
      readLE h 1 (HashOp.base v+120) = stop.toNat ∧
      readLE h 1 (HashOp.base v+104) = packed.toNat ∧
      ChainSeed e v h p xs ∧ Link.AtPC e.text e.domain s n (start+239) u h

theorem BaseHandler.chainOperands
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take sites.segments)
    (external : readLE e.initial 8 e.workspace = 0)
    (family : b.toNat/16 = 14)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((seed::first::stop::packed::count::tags)++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (seed::first::stop::packed::count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos (seed::first::stop::packed::count::tags) rest s t m) :
    ChainOperands e s lengths storage k (pos+1+4) (count::(tags++rest)) b stop packed
      (Batch.unitCost work) (calls+1) sites.hash
      (resolveChain k.ids.head? seed first packed (dispatchState st)) := by
  obtain ⟨v, _, h, _, caller, abi, current, live, sel, digit, endAt, field, done⟩ :=
    handler.chainHeader layout select code family paid before initial ready
  have prior := handler.readChainSeed layout code caller abi current live sel field done
  have entry := handler.ctrl.entry
  have := abi.sp
  have := entry.top
  have := entry.high
  have := entry.machine
  unfold resolveChain
  cases left : chainSeed k.ids.head? seed packed (dispatchState st) with
  | none => rw [left] at prior; exact prior
  | some pair =>
    obtain ⟨xs, after⟩ := pair
    rw [left] at prior
    obtain ⟨t, a, p, nextCursor, _, state, changes, active, span, hit⟩ := prior
    have saved := caller.keep (changes.spills abi entry handler.space.room (by decide))
    have startSel : readLE a 1 (HashOp.base v+80) = first.toNat :=
      (read_same _ _ fun i lo hi => changes i (by omega) (by unfold HashOp.base at hi; omega)).trans digit
    have later := handler.readChainIndex layout code external saved abi state active startSel hit
    simp only [Option.bind_some]
    cases right : chainIndex k.ids.head? first after with
    | none => rw [right] at later; exact later
    | some idx =>
      rw [right] at later
      obtain ⟨u, z, n, final, same, running, word, next⟩ := later
      have writes : PathSlotWrites e v 1208 z a := fun i away _ => same i away
      have keep (i : Nat) (lo : HashOp.base v+64 ≤ i) (hi : i < HashOp.base v+1208) :
          z i = h i :=
        (same i (.inl hi)).trans (changes i (by omega) (by unfold HashOp.base at hi; omega))
      refine ⟨v, u, z, p, nextCursor, n, saved.keep (writes.spills abi entry handler.space.room
        (by decide)), abi, final, running, word, ?_, ?_, ?_, next⟩
      · exact (read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans endAt
      · exact (read_same _ _ fun i lo hi => keep i (by omega) (by omega)).trans field
      exact span.keep (fun i _ hi => same i (by omega))
        (span.valid.keep fun i away _ => same i (by unfold HashOp.base; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
