import RegScript.CSource.Batch.Parser
import RegScript.CSource.Dispatch.Resolution
import RegScript.Verifier.Source.Batch
import RegScript.Verifier.Source.Stack

namespace RegScript.CSource.BatchCode
open Clang Dispatch
open RestrictedC.Verifier.Batch

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem row (i : Fin Release.batch.length) :
    Resolves (Release.batch.get i).program.name (Release.batch.get i).source := by
  have mem := List.get_mem Release.batch i
  refine ⟨_,Dispatch.lookup_import ?_,Release.batch_read _ mem⟩
  simp only [Release.imports,List.mem_append,mem,or_true,true_or]

theorem argument : Resolves "batch_argument" importedArgument := row ⟨1,by decide⟩
theorem visit : Resolves "rs_batch_visit" importedVisit := row ⟨2,by decide⟩
theorem frame : Resolves "run_deque_main" importedFrame := row ⟨3,by decide⟩

theorem layout : Resolves "deque_layout" importedLayout := row ⟨5,by decide⟩
theorem run : Resolves "run_deque_program" importedRun := row ⟨7,by decide⟩

private theorem cursor_read : (Release.stack.get ⟨0,by decide⟩).parsed := by check_clang_read

theorem cursor : Resolves "rs_cursor" RestrictedC.Verifier.Stack.importedCursor := by
  refine ⟨_,Dispatch.lookup_import (x := Release.stack.get ⟨0,by decide⟩) ?_,cursor_read⟩
  have mem := List.get_mem Release.stack ⟨0,by decide⟩
  simp only [Release.imports,List.mem_append,mem,or_true,true_or]

end RegScript.CSource.BatchCode
