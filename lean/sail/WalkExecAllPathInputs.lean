import WalkExecAllChainOperand
import WalkExecAllHashVectorInvoke
import ExecHashPathRead

/-! PATH reads the prefix and the encoded index from independent
  descriptors, allowing either payload to alias the other. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {w t r : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {args rest : Bytes} {b preSel indexSel : UInt8}

def PathOperands (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope)
    (pos : Nat) (tail : Bytes) (b : UInt8) (st : State) (work : Work)
    (calls : UInt32) (cursor start : Nat) (preSel indexSel : Option Bytes) :=
  match preSel, indexSel with
  | some xs, some ys =>
    ∃ v u h p q n, SliceCaller e v (e.start+356) b h ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos tail st h work calls cursor ∧
      HashOp.Active e.domain v u (e.start+356) h ∧ u 10 = 1 ∧
      HashSpan e lengths storage st v h 1192 p xs ∧
      HashSpan e lengths storage st v h 120 q ys ∧
      Link.AtPC e.text e.domain s n (start+56) u h
  | _, _ => e.result none s

theorem BaseHandler.pathOperands
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (family : b.toNat/16 = 7)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ((preSel::indexSel::args)++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b (preSel::indexSel::args) rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 7 pos (preSel::indexSel::args) rest s t m) :
    PathOperands e s lengths storage k (pos+1+2) (args++rest) b (dispatchState st)
      (Batch.unitCost work) (calls+1) cursor sites.hash
      (SourceOp.value st.registers st.banks k.ids.head? preSel)
      (SourceOp.value st.registers st.banks k.ids.head? indexSel) := by
  have image := handler.move.image
  obtain ⟨v, _, _, caller, abi, active, cmp, op, kind, _, hit, current⟩ :=
    handler.hashEnter layout (.inr (.inl rfl)) family paid before initial ready
  obtain ⟨_, _, frame, link, machine, rd, dest, entry⟩ :=
    select.path image hit active cmp op kind
  rw [List.cons_append, List.cons_append] at current
  have prior := handler.hashOperand abi current frame link machine rd dest (by decide) entry
  change HashOperand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (SourceOp.value st.registers st.banks k.ids.head? preSel) at prior
  cases left : SourceOp.value st.registers st.banks k.ids.head? preSel with
  | none =>
    rw [left] at prior
    obtain ⟨_, _, _, next, _, spills, alive, zero, failed, _⟩ := prior
    exact handler.hashReject (caller.keep spills) next.kept
      (code.firstCheck.reject layout image failed alive zero)
  | some xs =>
    rw [left] at prior
    obtain ⟨_, _, _, next, _, spills, alive, one, back, value⟩ := prior
    obtain ⟨p, preSpan⟩ := value xs rfl
    have caller' := caller.keep spills
    obtain ⟨_, _, frame', link', machine', rd', dest', entry'⟩ :=
      code.second image back alive one
    have later := handler.hashOperand abi next frame' link' machine' rd' dest' (by decide) entry'
    change HashOperand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (SourceOp.value st.registers st.banks k.ids.head? indexSel) at later
    cases right : SourceOp.value st.registers st.banks k.ids.head? indexSel with
    | none =>
      rw [right] at later
      obtain ⟨_, _, _, last, _, saved, live, zero, failed, _⟩ := later
      exact handler.hashReject (caller'.keep saved) last.kept
        (code.secondCheck.reject layout image failed live zero)
    | some ys =>
      rw [right] at later
      obtain ⟨h, u, n, last, same, saved, live, good, read, index⟩ := later
      obtain ⟨q, indexSpan⟩ := index ys rfl
      have := abi.reader
      have := abi.sp
      have retained := preSpan.header abi
        (fun i lo hi => same i (by omega) (by unfold HashOp.base at hi; omega))
        (same.writes (by decide))
      exact ⟨v, u, h, p, q, n, caller'.keep saved, abi, last, live, good, retained, indexSpan, read⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
