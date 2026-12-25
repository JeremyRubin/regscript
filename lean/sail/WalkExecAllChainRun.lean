import WalkExecAllChainExternal
import WalkExecAllChainZero
import ExecHashRoundsRun

/-! Both implementations return the same abstract chain result. The
  initial table chooses the implementation once the interval is nonempty. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge HashOp

variable {e : Main} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {k : Scope} {lengths storage slots pos cursor i fuel pc start : Nat}
  {site : BatchId.Site} {sites : BaseSites} {policy take reader writer cell : Nat}
  {work : Work} {calls : UInt32} {st : State} {parts : List Bytes}
  {sel : UInt8} {tags rest : Bytes}
  {b : UInt8} {slot len : Nat}

variable {svc : Link.Services} {prior : State} {seed : Bytes}
  {p idx stop width size total helper target : Nat} {effects : ReleaseControl.Effects State}
  {defs : List Routine}

structure ChainCode (code : List Insn) (start helper writer : Nat) : Prop where
  layout : HashOp.Layout code start
  dispatch : ChainDispatch code start helper
  result : ChainReturnCode code start
  vector : VectorCallCode code start writer
  store : HashOp.WriteCode code start
  frame : Rounds.Layout code helper
  loop : Rounds.LoopCode code helper

theorem BaseHandler.chainRun
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : ChainCode (loadLinked e.text 0) start helper writer)
    (write : StepWriter e lengths storage writer)
    (services : InstalledServices e svc)
    (low : 1 ≤ width) (high : width ≤ 8) (minSize : 1 ≤ size) (maxSize : size ≤ 32)
    (endBound : stop ≤ 255)
    {out : Option (Bytes × Nat × List Bytes × State)}
    (paid : ChainPaid e s lengths storage k pos rest b prior calls cursor start stop width size out) :
    ServiceRun svc (e.model (invariant e (Cells e lengths storage)) effects defs) s
      (out.bind (chainOutput svc.context b stop width size))
      (e.live (invariant e (Cells e lengths storage)) k pos rest) := by
  cases out with
  | none => exact Link.ThroughServices.done paid
  | some value =>
    obtain ⟨seed, idx, parts, st⟩ := value
    obtain ⟨v,w,m,work,fuel,p,caller,abi,ready,descriptors,span,valid,args,zero,hit⟩ := paid
    obtain ⟨count,limit,len,order⟩ := valid
    rw [Option.bind_some]
    by_cases empty : idx = stop
    · rw [if_pos empty] at hit
      simp only [chainOutput, empty, Nat.sub_self, VM.chainRounds, Option.bind_some,
        Nat.zero_mul, Nat.add_zero]
      exact handler.chainZero code.layout code.vector code.store write caller ready args hit
        (zero empty) len maxSize span.origin span.borrow
    rw [if_neg empty] at hit
    have active : idx < stop := by omega
    have image := handler.move.image
    have machine := handler.machine abi ready.state.budget
    have table := services.table.current ready.kept
    have field : readLE m 8 (v 10+8) = readLE e.initial 8 (e.v 10+8) := by
      rw [abi.machine]
      exact read_same _ _ fun i lo hi => ready.metadata.pointer i (.inl ⟨lo, hi⟩)
    obtain ⟨_,frame,ptr,entry,next⟩ := code.dispatch.choose image hit args
      machine.mapped machine.room field table.mapped table.room table.chain
    cases installed : svc.chainPC with
    | none =>
      have null : svc.chainTarget = 0 := by simp [Link.Services.chainTarget, installed]
      rw [if_pos null] at next
      obtain ⟨t,req,ctx,dest,call⟩ :=
        code.dispatch.fallback image next frame active endBound maxSize span.ptr
      have setup := handler.chainSetup abi ready descriptors span table field count len
        maxSize low high endBound active req ctx dest call
      have run := setup.run code.frame code.loop image call
      rw [req.counter, req.len, req.beginAt, req.endAt] at run
      refine run.bind ?_
      rintro back ⟨a,stable,⟨n,u,held,status,step⟩,result⟩
      rw [dest] at result
      exact handler.chainDone code.layout code.result code.vector code.store write caller
        abi ready req (.refl _ _) (.inr ⟨rfl,n,step⟩) (fun i _ => held i)
        (chainStable req count stable) status result limit endBound maxSize len
    | some target =>
      have addr : svc.chainTarget = address target := by
        simp [Link.Services.chainTarget, installed]
      rw [addr, if_neg (show address target ≠ 0 by unfold address RV64.origin; omega)] at next
      obtain ⟨t,req,user,out,call⟩ := code.dispatch.accelerated image next frame active
        endBound maxSize span.ptr table.user (table.chain.trans addr) table.mapped table.room
        ptr (entry.trans addr)
      have contract := span.chainCall abi descriptors installed count limit len minSize maxSize
        low high endBound active req user out
      refine Link.ThroughServices.call call contract ?_
      intro back u a live ram held status change
      refine handler.chainDone code.layout code.result code.vector code.store write caller
        abi ready req (.external _ _) (.inl ⟨rfl,live,ram⟩) held (.output change maxSize)
        status ?_ limit endBound maxSize len
      intro xs ok
      rw [ok] at change
      have := req.stack.top
      have := req.stack.fits 2
      exact change.borrow (by omega) (fun i lo hi => req.stack.mapped i (by omega) (by omega))
        (chainRounds_size maxSize len ok)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
