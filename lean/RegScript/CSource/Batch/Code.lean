import RegScript.CSource.Batch.Parser
import RegScript.CSource.Dispatch.Resolution
import RegScript.Verifier.Source.Batch

namespace RegScript.CSource.BatchCode
open Clang Dispatch
open RestrictedC.Verifier.Batch

set_option maxRecDepth 16384

theorem row (i : Fin Release.batch.length) :
    Resolves (Release.batch.get i).program.name (Release.batch.get i).source := by
  have mem := List.get_mem Release.batch i
  refine ⟨_,Dispatch.lookup_import ?_,Release.batch_read _ mem⟩
  simp only [Release.imports,List.mem_append,mem,or_true,true_or]

theorem argument : Resolves "batch_argument" importedArgument := row ⟨1,by decide⟩
theorem visit : Resolves "batch_visit" importedVisit := row ⟨2,by decide⟩
theorem frame : Resolves "deque_batch" importedFrame := row ⟨3,by decide⟩

end RegScript.CSource.BatchCode
