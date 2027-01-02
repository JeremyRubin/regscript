import WalkExecAllChainInputs
import WalkExecAllChainSegments
import WalkExecAllChainModel

/-! The CHAIN operand sequence ends at the return from rs_segments.
  Only a successful return reaches the length and fee checks. The
  initial span still points to its original payload after any pops. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor start p n : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {xs tags rest : Bytes}
  {b seed first stop packed count : UInt8}

def chainPrefix (ord : Option Nat) (seed first packed : UInt8) (tags : Bytes) (st : State) :=
  (resolveChain ord seed first packed st).bind fun (xs, idx, next) =>
    (SegmentOp.decode ord tags next).map fun (parts, after) => (xs, idx, parts, after)

/-- The machine rejects oversized seed spans before the index call.
    The model's exact state width check already rules them out. -/
theorem chainResult.prefix (ctx : VM.Context) (ord : Option Nat) (b seed first stop packed : UInt8)
    (tags : Bytes) (st : State) :
    chainResult ctx ord b seed first stop packed tags st =
      (chainPrefix ord seed first packed tags st).bind fun (xs, idx, parts, after) =>
        chainWrite ctx b xs idx stop.toNat (1 + packed.toNat/32) (1 + packed.toNat%32) parts after := by
  unfold chainResult chainPrefix resolveChain chainSeed chainIndex
  cases pathNode ord seed (1 + packed.toNat%32) st with
  | none => rfl
  | some pair =>
    obtain ⟨xs, next⟩ := pair
    simp only [Option.bind_some]
    by_cases wide : xs.length ≤ 32
    · rw [if_pos wide]
      simp only [Option.bind_some]
      cases chainStart ord first next with
      | none => rfl
      | some ys =>
        simp only [Option.bind_some]
        split
        · simp only [Option.map_some, Option.bind_some]
          cases SegmentOp.decode ord tags next <;> rfl
        rfl
    rw [if_neg wide]
    cases chainStart ord first next with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some]
      split
      · cases SegmentOp.decode ord tags next with
        | none => rfl
        | some pair =>
          obtain ⟨parts, after⟩ := pair
          simp only [Option.bind_some, chainWrite, if_neg (by omega :
            ¬ (parts.length ≤ 62 ∧ parts.flatten.length + (1 + packed.toNat/32) +
              (1 + packed.toNat%32) ≤ 1024 ∧ xs.length = 1 + packed.toNat%32 ∧
              VM.unsigned ys ≤ stop.toNat))]
          rfl
      rfl

def ChainPrefix (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (calls : UInt32) (start : Nat)
    (stop packed : UInt8) : Option (Bytes × Nat × List Bytes × State) → Prop
  | none => e.result none s
  | some (xs, idx, parts, after) =>
    ∃ v u w m a work fuel p cursor,
      SliceCaller e v (e.start+265) b m ∧ BaseArgs e.v v e.start b ∧ HashSlots e v u 136 ∧
      SegmentState e u lengths storage k pos rest after m a work calls cursor parts ∧
      HashOp.Active e.domain v w (e.start+265) m ∧ w 10 = 1 ∧ w 19 = idx ∧
      readLE m 8 (HashOp.base v+136) = parts.length ∧
      readLE m 1 (HashOp.base v+120) = stop.toNat ∧ readLE m 1 (HashOp.base v+104) = packed.toNat ∧
      ChainSeed e v m p xs ∧
      Link.AtPC e.text e.domain s fuel (start+245) w m

theorem ChainSeed.afterSegments (span : ChainSeed e v a p xs)
    (slots : HashSlots e v u 136) (saved : SegmentSaved e u m a) :
    ChainSeed e v m p xs :=
  ⟨slots.beforeCount saved (by decide) span.ptr,
    slots.beforeCount saved (offset := 56) (by decide) span.size,
    saved.borrow span.valid span.borrow, span.valid, span.writer⟩

private theorem BaseHandler.chainReturn {out : Option (List Bytes × State)}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (check : HashOp.ReadCheck (loadLinked e.text 0) (sites.hash+245) (sites.hash+338))
    (caller : SliceCaller e v (e.start+265) b a) (abi : BaseArgs e.v v e.start b)
    (slots : HashSlots e v u 136) (active : HashOp.Active e.domain v u (e.start+265) a)
    (index : u 19 = n) (endAt : readLE a 1 (HashOp.base v+120) = stop.toNat)
    (field : readLE a 1 (HashOp.base v+104) = packed.toNat)
    (span : ChainSeed e v a p xs)
    (returned : SegmentReturn e s u (sites.hash+245) lengths storage k pos rest a calls cursor out) :
    ChainPrefix e s lengths storage k pos rest b calls sites.hash stop packed
      (out.map fun (parts, after) => (xs, n, parts, after)) := by
  cases out with
  | none =>
    obtain ⟨m, answer, saved, kept⟩ := returned
    obtain ⟨_, _, live, failed, _, step⟩ := slots.resumeChain abi active answer saved
    exact handler.hashReject (caller.keep (saved.spills slots.toSegmentArgs)) kept
      (check.reject layout handler.move.image step live failed)
  | some pair =>
    obtain ⟨parts, after⟩ := pair
    obtain ⟨m, work, current, answer, count⟩ := returned
    obtain ⟨fuel, w, live, ok, first, hit⟩ := slots.resumeChain abi active answer current.saved
    have kept := caller.keep (current.saved.spills slots.toSegmentArgs)
    rw [slots.dest] at count
    exact ⟨v, u, w, m, a, work, fuel, p, cursor, kept, abi, slots, current, live, ok,
      first.trans index, count, slots.beforeCount current.saved (by decide) endAt,
      slots.beforeCount current.saved (by decide) field, span.afterSegments slots current.saved, hit⟩

theorem BaseHandler.chainRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source take sites.segments)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (check : HashOp.ReadCheck (loadLinked e.text 0) (sites.hash+245) (sites.hash+338))
    (external : readLE e.initial 8 e.workspace = 0)
    (family : b.toNat/16 = 14) (size : count.toNat = tags.length)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((seed::first::stop::packed::count::tags)++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (seed::first::stop::packed::count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos (seed::first::stop::packed::count::tags) rest s t m) :
    ChainPrefix e s lengths storage k (pos+1+(seed::first::stop::packed::count::tags).length)
      rest b (calls+1) sites.hash stop packed
      (chainPrefix k.ids.head? seed first packed tags (dispatchState st)) := by
  have operands := handler.chainOperands layout select code external family paid before initial ready
  unfold chainPrefix
  cases read : resolveChain k.ids.head? seed first packed (dispatchState st) with
  | none => rw [read] at operands; exact operands
  | some value =>
    obtain ⟨xs, idx, after⟩ := value
    rw [read] at operands
    obtain ⟨v, _, _, p, _, _, caller, abi, current, active, word, endAt, field, span, hit⟩ := operands
    obtain ⟨_, _, live, link, machine, rd, buffer, dest, index, call⟩ :=
      code.callSegments handler.move.image hit active word
    obtain ⟨u, held, slots, running, result⟩ :=
      handler.chainSegments segments abi current live link machine rd buffer dest size call
    rw [show pos+1+(seed::first::stop::packed::count::tags).length = pos+1+4+1+tags.length
      by simp only [List.length_cons]; omega]
    exact handler.chainReturn layout check caller abi slots running ((held 19 rfl).trans index)
      endAt field span result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
