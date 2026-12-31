import Zstd.Build.Init
import Zstd.Build.Scatter
import Zstd.Build.Complete

/-! All three passes of build_fse. The caller need not initialize any
    byte of the output table or any of the local counters. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Verifier

variable {domain : Nat → Prop} {w : Registers} {log fuel pc : Nat} {freq : List Int}
  {s : Cpu} {m : RAM}

theorem Frame.run (h : Frame domain w log freq) (data : Frequencies w m freq)
    (link : w 1 = address pc) (hit : Link.AtPC text domain s fuel ZstdPC.buildFse w m) :
    ∃ n u a table, Preserved w u ∧ Link.AtPC text domain s (fuel+n) pc u a ∧
      Outside w log m a ∧ Zstd.buildFse log freq = some table ∧ table.log = log ∧
      Entries w a table.entries ∧ table.entries.size = 2^log := by
  obtain ⟨j,t,b,init,regs,high,counts,tail,keep⟩ := initTable h data hit
  obtain ⟨k,v,placedAt,fixed⟩ := scatter h (keep.frequencies h data) regs high init
  obtain ⟨kept,ready,symbols,size,live⟩ := h.placed counts tail
  obtain ⟨l,u,a,result,abi,done,stable,matchRows,entries,len⟩ :=
    h.finish fixed link ready symbols size live placedAt
  refine ⟨j+k+l,u,a,⟨log,result.2⟩,abi,by rw [← Nat.add_assoc,← Nat.add_assoc]; exact done,
    (keep.trans kept).trans stable,?_,rfl,entries,len⟩
  rw [h.valid.build]
  unfold tableSymbols at matchRows
  rw [matchRows]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
