import WalkExecAllChainInputs
import WalkExecAllChainHeader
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

def chainPrefix (ord : Option Nat) (seed first : UInt8) (tags : Bytes) (st : State) :=
  (SourceOp.value st.registers st.banks ord seed).bind fun xs =>
    (SourceOp.value st.registers st.banks ord first).bind fun ys =>
      if ys.length ≤ 8 then
        (SegmentOp.decode ord tags st).map fun (parts, after) =>
          (xs, VM.unsigned ys, parts, after)
      else none

theorem chainResult.prefix (ctx : VM.Context) (ord : Option Nat) (b seed first stop packed : UInt8)
    (tags : Bytes) (st : State) :
    chainResult ctx ord b seed first stop packed tags st =
      (chainPrefix ord seed first tags st).bind fun (xs, idx, parts, after) =>
        chainWrite ctx b xs idx stop.toNat (1 + packed.toNat/32) (1 + packed.toNat%32) parts after := by
  unfold chainResult chainPrefix
  cases SourceOp.value st.registers st.banks ord seed with
  | none => rfl
  | some xs =>
    cases SourceOp.value st.registers st.banks ord first with
    | none => rfl
    | some ys =>
      simp only [Option.bind_some]
      split
      · cases SegmentOp.decode ord tags st <;> rfl
      rfl

def ChainPrefix (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (st : State) (calls : UInt32) (cursor start : Nat)
    (stop packed : UInt8) : Option (Bytes × Nat × List Bytes × State) → Prop
  | none => e.result none s
  | some (xs, idx, parts, after) =>
    ∃ v u w m a work fuel p,
      SliceCaller e v (e.start+248) b m ∧ BaseArgs e.v v e.start b ∧ HashSlots e v u 136 ∧
      SegmentState e u lengths storage k pos rest after m a work calls cursor parts ∧
      HashOp.Active e.domain v w (e.start+248) m ∧ w 10 = 1 ∧ w 19 = idx ∧
      readLE m 8 (HashOp.base v+136) = parts.length ∧
      readLE m 1 (HashOp.base v+120) = stop.toNat ∧ readLE m 1 (HashOp.base v+104) = packed.toNat ∧
      HashSpan e lengths storage st v m 48 p xs ∧
      Link.AtPC e.text e.domain s fuel (start+150) w m

theorem HashSpan.afterSegments (span : HashSpan e lengths storage st v a 48 p xs)
    (slots : HashSlots e v u 136) (saved : SegmentSaved e u m a) :
    HashSpan e lengths storage st v m 48 p xs :=
  ⟨slots.beforeCount saved (by decide) span.ptr,
    slots.beforeCount saved (offset := 56) (by decide) span.size,
    saved.borrow span.valid span.borrow, span.small, span.valid, span.origin⟩

private theorem BaseHandler.chainReturn {out : Option (List Bytes × State)}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (check : HashOp.ReadCheck (loadLinked e.text 0) (sites.hash+150) (sites.hash+288))
    (caller : SliceCaller e v (e.start+248) b a) (abi : BaseArgs e.v v e.start b)
    (slots : HashSlots e v u 136) (active : HashOp.Active e.domain v u (e.start+248) a)
    (index : u 19 = n) (endAt : readLE a 1 (HashOp.base v+120) = stop.toNat)
    (field : readLE a 1 (HashOp.base v+104) = packed.toNat)
    (span : HashSpan e lengths storage st v a 48 p xs)
    (returned : SegmentReturn e s u (sites.hash+150) lengths storage k pos rest a calls cursor out) :
    ChainPrefix e s lengths storage k pos rest b st calls cursor sites.hash stop packed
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
    exact ⟨v, u, w, m, a, work, fuel, p, kept, abi, slots, current, live, ok,
      first.trans index, count, slots.beforeCount current.saved (by decide) endAt,
      slots.beforeCount current.saved (by decide) field, span.afterSegments slots current.saved, hit⟩

theorem BaseHandler.chainRead
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.ChainReadCode (loadLinked e.text 0) sites.hash sites.byte sites.operand sites.segments)
    (segments : SegmentCode (loadLinked e.text 0) sites.segments start sites.source)
    (check : HashOp.ReadCheck (loadLinked e.text 0) (sites.hash+150) (sites.hash+288))
    (family : b.toNat/16 = 14) (size : count.toNat = tags.length)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ((seed::first::stop::packed::count::tags)++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (seed::first::stop::packed::count::tags) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 14 pos (seed::first::stop::packed::count::tags) rest s t m) :
    ChainPrefix e s lengths storage k (pos+1+(seed::first::stop::packed::count::tags).length)
      rest b (dispatchState st) (calls+1) cursor sites.hash stop packed
      (chainPrefix k.ids.head? seed first tags (dispatchState st)) := by
  have operands := handler.chainOperands layout select code family paid before initial ready
  unfold chainPrefix
  rw [show (dispatchState st).registers = st.registers from rfl,
    show (dispatchState st).banks = st.banks from rfl]
  cases left : SourceOp.value st.registers st.banks k.ids.head? seed with
  | none =>
    rw [left] at operands
    exact operands
  | some xs =>
    rw [left] at operands
    cases right : SourceOp.value st.registers st.banks k.ids.head? first with
    | none =>
      rw [right] at operands
      exact operands
    | some ys =>
      rw [right] at operands
      obtain ⟨v, u, h, p, q, _, caller, abi, current, active, ok, span, index, hit⟩ := operands
      simp only [List.cons_append] at current
      have run := handler.chainHeader layout code segments caller abi current active ok span index size hit
      simp only [Option.bind_some]
      split
      · rename_i small
        rw [if_pos small] at run
        obtain ⟨_, _, kept, slots, live, startAt, endAt, field, retained, result⟩ := run
        rw [show pos+1+(seed::first::stop::packed::count::tags).length = pos+1+2+2+1+tags.length
          by simp only [List.length_cons]; omega]
        exact handler.chainReturn layout check kept abi slots live startAt endAt field retained result
      rename_i wide
      rw [if_neg wide] at run
      exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
