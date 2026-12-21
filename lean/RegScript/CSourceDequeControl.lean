import RegScript.Verifier.Source.Batch

namespace RegScript.CSource.DequeControl

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def registerCount : Nat := cEnumValue! "RS_REGISTERS"

def source := cTree! "verify.c" "run_deque_program" ["-D_FORTIFY_SOURCE=0"]

theorem source_eq : source = RestrictedC.Verifier.Batch.runDequeProgram.tree false :=
  RestrictedC.Verifier.Batch.run_deque_program_source

end RegScript.CSource.DequeControl
