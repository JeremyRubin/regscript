import WalkExecAllPathInputs
import WalkExecAllPathSource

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
      SliceCaller e v (e.start+273) b m ∧ BaseArgs e.v v e.start b ∧
      WriteState e lengths storage k pos rest st m work calls cursor ∧
      PathArgs e.domain v w (e.start+273) m index width size mode ∧
      index < 256^width ∧ w 11 = sel.toNat ∧
      HashSpan e lengths storage st v m 1224 p pre ∧
      Link.AtPC e.text e.domain s fuel (if sel = 0xff then start+360 else start+239) w m

theorem BaseHandler.readPathAddress {f : HashOp.PathFields}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (select : HashOp.SelectCode (loadLinked e.text 0) sites.hash sites.byte)
    (code : HashOp.PathReadCode (loadLinked e.text 0) sites.hash sites.byte sites.source)
    (source : HashOp.PathNodeCode (loadLinked e.text 0) sites.hash sites.source take)
    (family : b.toNat/16 = 7)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      (f.wire++rest) st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b f.wire rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites 7 pos f.wire rest s t m) :
    if f.canonical then
      PathAddress e s lengths storage k (pos+1+f.wire.length) rest b (dispatchState st)
        (Batch.unitCost work) (calls+1) cursor sites.hash f.mode f.node
        (1+f.widths.toNat/32) (1+f.widths.toNat%32)
        (pathAddress k.ids.head? f.pre f.index (1+f.widths.toNat/32) (dispatchState st))
    else e.result none s := by
  have header := handler.pathHeader layout select code family paid before initial ready
  by_cases canonical : f.canonical
  case neg =>
    rw [if_neg canonical] at header ⊢
    exact header
  rw [if_pos canonical] at header ⊢
  obtain ⟨v,h,caller,abi,current,tag,mode,field,idx,node,_,_,live,hit⟩ := header
  have image := handler.move.image
  obtain ⟨_,_,first,link,machine,byte,dest,entry⟩ := code.loadPrefix (f := f) image hit live tag
  have prior := handler.hashSource abi current first.toFrame link machine byte dest (by decide) entry
  unfold pathAddress
  cases left : SourceOp.value (dispatchState st).registers (dispatchState st).banks k.ids.head? f.pre with
  | none =>
    rw [left] at prior
    obtain ⟨_,_,held,zero,back⟩ := prior
    exact handler.hashReject caller current.kept
      (code.preCheck.reject layout image back (first.keep held (fun _ _ _ => rfl)) zero)
  | some xs =>
    rw [left] at prior
    obtain ⟨a,p,next,same,span,_,_,held,one,back⟩ := prior
    have := abi.sp
    have := live.stack.top
    have kept := caller.keep (a := a) (fun i area => same i (by unfold HashOp.base; omega))
    have alive := first.keep (a := a) held (fun i lo hi => same i (by omega))
    obtain ⟨_,_,second,link',machine',byte',dest',entry'⟩ :=
      code.second (sel := f.index) image back alive one
        ((read_same _ _ fun i lo hi => same i (by omega)).trans idx)
    have later := handler.hashSource abi next second.toFrame link' machine' byte' dest'
      (by decide) entry'
    cases right : SourceOp.value (dispatchState st).registers (dispatchState st).banks
        k.ids.head? f.index with
    | none =>
      rw [right] at later
      obtain ⟨_,_,saved,zero,failed⟩ := later
      exact handler.hashReject kept next.kept
        (code.ixCheck.reject layout image failed (second.keep saved (fun _ _ _ => rfl)) zero)
    | some ys =>
      rw [right] at later
      obtain ⟨z,_,after,still,ix,_,_,saved,ok,done⟩ := later
      have restored := kept.keep (a := z) (fun i area => still i (by unfold HashOp.base; omega))
      have active := second.keep (a := z) saved (fun i lo hi => still i (by omega))
      have read := code.readIndex layout image done active ok ix.ptr ix.size ix.borrow
      simp only [Option.bind_some]
      by_cases short : ys.length ≤ 8
      · rw [if_pos short] at read ⊢
        obtain ⟨_,_,frame,index,step⟩ := read
        have unchanged (j : Nat) (away : j < 144 ∨ 160 ≤ j) (small : j < 1224) :
            readLE z 1 (HashOp.base v+j) = readLE h 1 (HashOp.base v+j) :=
          read_same _ _ fun i lo hi => (still i (by omega)).trans (same i (by omega))
        have check := source.validate layout image step frame index
          ((unchanged 167 (by decide) (by decide)).trans mode)
          ((unchanged 111 (by decide) (by decide)).trans field)
          ((unchanged 110 (by decide) (by decide)).trans node)
        by_cases fits : VM.unsigned ys < 256^(1+f.widths.toNat/32)
        · rw [if_pos fits] at check ⊢
          obtain ⟨_,args,selector,reached⟩ := check
          exact ⟨v,_,_,p,_,restored,abi,after,args,fits,selector,
            span.header abi (fun i lo hi => still i (by omega))
              (fun i area _ => still i (by omega)),reached⟩
        rw [if_neg fits] at check ⊢
        exact handler.hashReject restored after.kept check
      rw [if_neg short] at read ⊢
      exact handler.hashReject restored after.kept read

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
