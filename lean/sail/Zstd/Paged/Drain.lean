import Zstd.Paged.DrainPlain
import Zstd.Paged.DrainCoded
import Zstd.Huffman.FinishState

/-! Requesting every remaining byte checks exact bitstream ends.
    This includes the empty fourth stream in a four-way header. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Drain

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open Zstd.LiteralSource

variable {domain : Nat → Prop} {sp frame work lo hi n tag src : Nat}
  {m a : RAM} {data buf : ByteArray} {p rest : Pending}
variable {o : Output} {s : Cpu} {w t v : Registers} {k pc pos len dist : Nat}
  {initial z : RAM} {old made : Zstd.Bytes}

theorem Request.emit (h : Request domain o w m initial work lo hi p old pc)
    (hit : Link.AtPC text domain s k ZstdPC.emit w m) :
    ThroughPages domain o.visit o.arg (Returned domain o w m initial work lo hi p old pc) s := by
  cases p with
  | plain => exact h.raw hit
  | coded => exact h.coded hit

theorem all (p : Pending) : p.drain = (p.take p.count).map Prod.fst := by
  cases p with
  | plain => simp [Pending.drain,Pending.count,Pending.take]
  | coded tree width ss =>
    rw [Pending.drain,Pending.count,Pending.take,Emit.copyAll]
    cases drain .empty ss <;> rfl

theorem run : Runs := by
  intro domain o w m initial work lo hi sp p old s k pc area stored hist size regs
    stack link ptr desc count hit
  subst sp
  have req : Request domain o w m initial work lo hi p old pc :=
    ⟨area,stored,hist,by omega,by omega,regs,link,ptr,desc⟩
  apply (req.emit hit).map
  rintro back ds ⟨fuel,t,a,keep,path,same,res⟩
  refine ⟨fuel,t,a,keep,path,same,?_⟩
  rw [count] at res
  rw [all]
  cases eq : p.take p.count with
  | none =>
    rw [eq] at res
    exact res
  | some pair =>
    obtain ⟨b,r⟩ := pair
    rw [eq] at res
    obtain ⟨ok,len,endHist,trace,_⟩ := res
    exact ⟨ok,len,endHist,trace⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Drain
