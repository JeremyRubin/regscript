import WalkExecAllPathRead
import ExecHashPathDebit

/-! Charge only after both input reads succeed. At the first leaf
  or parent check the receipt, borrowed spans and shared descriptors
  correspond to the same post-charge state. -/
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

def pathFee (width size depth leaf : Nat) (inputs : Bytes × Nat × Bytes × Bytes × State) :=
  let (pre, index, node, siblings, st) := inputs
  let total := pre.length+2*width+2*size
  let cost := Compute.path total depth leaf
  if total ≤ 1024 then
    if cost ≤ st.remaining then
      some (pre, index, node, siblings, {st with remaining := st.remaining-cost})
    else none
  else none

def pathSetup (ord : Option Nat) (preSel indexSel mode packed sel : UInt8) (st : State) :=
  let width := 1+packed.toNat/32
  let size := 1+packed.toNat%32
  (pathInputs ord preSel indexSel mode sel width size st).bind
    (pathFee width size (mode.toNat%128) (mode.toNat/128))

theorem pathResult.setup (ctx : VM.Context) (ord : Option Nat)
    (b preSel indexSel mode packed sel : UInt8) (st : State) :
    pathResult ctx ord b preSel indexSel mode packed sel st =
      (pathSetup ord preSel indexSel mode packed sel st).bind
        fun (pre, index, node, siblings, after) =>
          pathOutput ctx b pre (1+packed.toNat/32) (1+packed.toNat%32) index
            (mode.toNat%128) (mode.toNat/128) node siblings after := by
  rw [pathResult.inputs]
  dsimp only [pathSetup]
  cases pathInputs ord preSel indexSel mode sel (1+packed.toNat/32) (1+packed.toNat%32) st with
  | none => rfl
  | some value =>
    obtain ⟨pre, index, node, siblings, after⟩ := value
    simp only [Option.bind_some, pathFee, pathCharge]
    split
    · split <;> rfl
    rfl

def PathPaid (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (calls : UInt32) (start width size depth leaf : Nat) :
    Option (Bytes × Nat × Bytes × Bytes × State) → Prop
  | none => e.result none s
  | some (pre, index, node, siblings, st) =>
    ∃ v w m work cursor fuel p q sib,
      SliceCaller e v (e.start+273) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      PathHeader v m p pre.length q sib width size depth leaf ∧
      PathLive e.domain v w (e.start+273) m index width size depth ∧ w 11 = HashOp.base v+88 ∧
      Link.AtPC e.text e.domain s fuel (if leaf = 0 then start+454 else start+535) w m ∧
      index < 2^64 ∧ leaf ≤ 1 ∧ (∀ u, WriterSource e u q node) ∧
      1 ≤ width ∧ width ≤ 8 ∧ 1 ≤ size ∧ size ≤ 32 ∧ depth ≤ 127 ∧
      node.length = size ∧ siblings.length = depth*size ∧
      SourceOp.Borrow e.domain m p pre ∧ (p+pre.length ≤ HashOp.base v ∨ v 2 ≤ p) ∧
      SourceOp.Borrow e.domain m q node ∧ (q+node.length ≤ HashOp.base v ∨ v 2 ≤ q) ∧
      SourceOp.Borrow e.domain m sib siblings ∧
      (sib+siblings.length ≤ HashOp.base v ∨ v 2 ≤ sib ∨ siblings = [])

private theorem WriteState.pathDebit {cost : Nat}
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v (e.start+273) b m) (abi : BaseArgs e.v v e.start b)
    (enough : cost ≤ st.remaining)
    (same : ∀ i, (i < HashOp.base v+16 ∨ HashOp.base v+280 ≤ i) →
      a i = receipt v m (bodyCost work cost) i) :
    WriteState e lengths storage k pos rest {st with remaining := st.remaining-cost}
      a (bodyCost work cost) calls cursor ∧ SliceCaller e v (e.start+273) b a := by
  have entry := handler.ctrl.entry
  have := abi.sp
  have := abi.machine
  have := entry.top
  have := entry.high
  have := entry.machine
  have := handler.space.room
  unfold HashOp.base at same
  have debit : MeterWrites e.v (receipt v m (bodyCost work cost)) m :=
    fun i away => receipt_outside _ _ _ _ (by omega)
  have read : ReadStep e.v a m := fun i area _ outside =>
    (same i (by omega)).trans (debit i outside)
  have budget := (ready.state.budget.receipt abi.machine (bodyCost work cost)).keep
    (a := a) (fun i lo _ => same i (by omega))
  have balance := ready.words.remaining.symm.trans ready.state.budget.balance
  have words := ready.words.charged (ticks := 0) ready.bound balance enough ready.state.budget
    (by simpa using budget) (read.range.hash entry)
  refine ⟨⟨?_, ready.frames.read entry read rfl, ready.root, ready.head,
    read.inactive entry ready.idle, read.stream entry ready.stream, ready.remaining,
    Nat.le_trans (Nat.sub_le _ _) ready.bound, words, ready.kept.store read.range.store,
    ready.metadata.control entry read.range, ready.backed,
    handler.ctrl.keep (ticks := 0) ready.cells read.range enough⟩,
    (caller.keep (debit.spills entry)).keep (fun i live => same i (by omega))⟩
  apply readArgs (args := []) ready.state entry handler.origin handler.space read budget
  exact (read_same _ _ fun i lo hi =>
    (same i (by omega)).trans (debit.stack entry i (by omega))).trans
    ready.state.driver.current.position

private theorem BaseHandler.pathChargeInputs {out : Option (Bytes × Nat × Bytes × Bytes × State)}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) start)
    (fee : PathFeeCode (loadLinked e.text 0) start)
    (init : PathStartCode (loadLinked e.text 0) start)
    (low : 1 ≤ width) (high : width ≤ 8) (positive : 1 ≤ size) (bound : size ≤ 32)
    (input : PathInputs e s lengths storage k pos rest b work calls start mode width size out) :
    PathPaid e s lengths storage k pos rest b calls start width size (mode.toNat%128) (mode.toNat/128)
      (out.bind (pathFee width size (mode.toNat%128) (mode.toNat/128))) := by
  cases out with
  | none => exact input
  | some value =>
    obtain ⟨pre, index, node, siblings, after⟩ := value
    obtain ⟨v, w, m, cursor, _, p, q, sib, caller, abi, ready, args, levels, fits, small,
      nodeLen, siblingsLen, ptr, len, seed, sizeRead, restPtr, preBytes, preSafe, nodeBytes,
      siblingBytes, hit⟩ := input
    have data := handler.machine abi ready.state.budget
    have budget := ready.state.budget.balance.symm.trans ready.words.remaining
    have check := fee.approve layout handler.move.image hit args levels data len low high bound small
    dsimp only at check
    rw [budget] at check
    have room : pre.length+2*width+2*size ≤ 1024 := by omega
    simp only [Option.bind_some, pathFee, if_pos room]
    split
    · rename_i enough
      rw [if_pos enough] at check
      obtain ⟨_, priced, step⟩ := check
      obtain ⟨header, u, live, dst, reached⟩ :=
        init.enter handler.move.image step priced data ptr len seed sizeRead restPtr high room
          (by rw [budget]; exact enough)
      let cost := Compute.path (pre.length+2*width+2*size) (mode.toNat%128) (mode.toNat/128)
      let a := pathInitial v m (bodyCost work cost) p pre.length q width size
        (mode.toNat%128) (mode.toNat/128)
      obtain ⟨paid, saved⟩ := ready.pathDebit (a := a) handler caller abi enough
        (fun _ away => pathInitial.keep away)
      have kept {r : Nat} {xs : Bytes} (old : PathBytes e m r xs) : SourceOp.Borrow e.domain a r xs := by
        have := abi.sp
        have := abi.machine
        exact (old.keep (a := a) fun i stack meter _ =>
          (pathInitial.keep (by unfold HashOp.base; omega)).trans
            (receipt_outside _ _ _ _ (by omega))).borrow
      have indexBound : index < 2^64 :=
        Nat.lt_of_lt_of_le fits
          (show 256^width ≤ 256^8 from Nat.pow_le_pow_right (by decide) high)
      have := mode.toNat_lt
      refine ⟨v, u, a, _, cursor, _, p, q, sib, saved, abi, paid, header, live, dst,
        reached, indexBound, by omega, nodeBytes.writer, low, high, positive, bound, by omega,
        nodeLen, siblingsLen, kept preBytes, preSafe, kept nodeBytes, nodeBytes.safe abi (by omega),
        kept siblingBytes, ?_⟩
      by_cases empty : siblings.length = 0
      · exact .inr (.inr (List.length_eq_zero_iff.mp empty))
      have := siblingBytes.safe abi empty
      omega
    rename_i short
    rw [if_neg short] at check
    have := args.stack.top
    have := abi.sp
    have := handler.space.room
    have same (i : Nat) (outside : i < HashOp.base v + 16 ∨ HashOp.base v + 56 ≤ i) :=
      pathCounts.keep (m := m) (leaf := mode.toNat/128) (depth := mode.toNat%128)
        (total := pre.length+2*width+2*size) outside
    exact handler.hashReject (caller.keep (fun i area => same i (by unfold HashOp.base; omega)))
      (fun i byte bank => (same i (by have := byte.stack; unfold HashOp.base; omega)).trans (ready.kept i byte bank)) check

theorem BaseHandler.payPath {f : HashOp.PathFields}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (fee : PathFeeCode (loadLinked e.text 0) sites.hash)
    (init : PathStartCode (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (read : PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source)
    (node : PathNodeCode (loadLinked e.text 0) sites.hash sites.source take)
    (family : b.toNat/16 = 7)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (f.wire++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b f.wire rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 7 pos f.wire rest s t m) :
    if f.canonical then
      PathPaid e s lengths storage k (pos+1+f.wire.length) rest b (calls+1) sites.hash
        (1+f.widths.toNat/32) (1+f.widths.toNat%32) (f.mode.toNat%128) (f.mode.toNat/128)
        (pathSetup k.ids.head? f.pre f.index f.mode f.widths f.node (dispatchState st))
    else e.result none s := by
  have address := handler.readPathAddress layout select read node family paid before initial ready
  by_cases canonical : f.canonical
  case neg =>
    rw [if_neg canonical] at address ⊢
    exact address
  rw [if_pos canonical] at address ⊢
  have := f.widths.toNat_lt
  have input := handler.readPathInputs layout node (by omega) address
  exact handler.pathChargeInputs layout fee init (by omega) (by omega) (by omega) (by omega) input

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
