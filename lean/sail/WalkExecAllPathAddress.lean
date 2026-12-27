import WalkExecAllPathInputs
import WalkExecAllPathModel
import ExecHashPathStream

/-! Read and check the numeric PATH address before obtaining the
  node. The prefix descriptor remains valid throughout both checks. -/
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

def pathAddress (ord : Option Nat) (preSel indexSel : UInt8) (width : Nat) (st : State) :=
  (SourceOp.value st.registers st.banks ord preSel).bind fun pre =>
    (SourceOp.value st.registers st.banks ord indexSel).bind fun encoded =>
      if encoded.length ≤ 8 then
        if VM.unsigned encoded < 256^width then some (pre, VM.unsigned encoded) else none
      else none

def PathAddress (e : Main) (s : Cpu) (lengths storage : Nat) (k : Scope) (pos : Nat)
    (rest : Bytes) (b : UInt8) (st : State) (work : Work) (calls : UInt32) (cursor start : Nat)
    (mode sel : UInt8) (width size : Nat) : Option (Bytes × Nat) → Prop
  | none => e.result none s
  | some (pre, index) =>
    ∃ v w m p fuel,
      SliceCaller e v (e.start+248) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      PathArgs e.domain v w (e.start+248) m index width size mode ∧
      index < 256^width ∧ w 11 = sel.toNat ∧
      HashSpan e lengths storage st v m 1208 p pre ∧
      Link.AtPC e.text e.domain s fuel (if sel = 0xff then start+253 else start+104) w m

theorem BaseHandler.readPathAddress
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (code : HashOp.PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.operand)
    (source : HashOp.PathNodeCode (loadLinked e.text 0) sites.hash sites.source take)
    (family : b.toNat/16 = 7)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([preSel,indexSel,mode,packed,sel]++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b [preSel,indexSel,mode,packed,sel] rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 7 pos [preSel,indexSel,mode,packed,sel] rest s t m) :
    PathAddress e s lengths storage k (pos+1+5) rest b (dispatchState st)
      (Batch.unitCost work) (calls+1) cursor sites.hash mode sel (1+packed.toNat/32) (1+packed.toNat%32)
      (pathAddress k.ids.head? preSel indexSel (1+packed.toNat/32) (dispatchState st)) := by
  have operands := handler.pathOperands layout select code family paid before initial ready
  unfold pathAddress
  rw [show (dispatchState st).registers = st.registers from rfl,
    show (dispatchState st).banks = st.banks from rfl]
  cases left : SourceOp.value st.registers st.banks k.ids.head? preSel with
  | none =>
    rw [left] at operands
    exact operands
  | some xs =>
    rw [left] at operands
    cases right : SourceOp.value st.registers st.banks k.ids.head? indexSel with
    | none =>
      rw [right] at operands
      exact operands
    | some ys =>
      rw [right] at operands
      obtain ⟨v, u, h, p, q, _, caller, abi, current, active, ok, span, idx, hit⟩ := operands
      have image := handler.move.image
      have read := code.readIndex layout image hit active ok idx.ptr idx.size idx.borrow
      simp only [Option.bind_some]
      by_cases short : ys.length ≤ 8
      · rw [if_pos short] at read ⊢
        obtain ⟨_, _, frame, index, next⟩ := read
        simp only [List.cons_append, List.nil_append] at current
        obtain ⟨above, separate, header, wire, input⟩ := current.hashRead handler abi
        obtain ⟨_, _, live, val, flags, field, selector, tail, step⟩ :=
          code.fields handler.links.leaf next frame index above separate header wire input
        obtain ⟨after, spills⟩ :=
          current.hashAdvance (pre := [mode,packed,sel]) handler abi tail pathRAM.writes
        have kept := caller.keep spills
        have check := source.validate layout image step live val flags field selector
        by_cases fits : VM.unsigned ys < 256^(1+packed.toNat/32)
        · rw [if_pos fits] at check ⊢
          obtain ⟨_, args, byte, reached⟩ := check
          refine ⟨v, _, _, p, _, kept, abi, after, args, fits, byte,
            span.header abi ?_ pathRAM.writes, reached⟩
          have := abi.sp
          have := abi.reader
          exact fun i lo hi => pathRAM.keep (by omega) (by unfold HashOp.base at hi; omega)
        rw [if_neg fits] at check ⊢
        exact handler.hashReject kept after.kept check
      rw [if_neg short] at read ⊢
      exact handler.hashReject caller current.kept read

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
