import RegScript.Verifier.Source.Walk
import RegScript.CSourceFrontend

namespace RegScript.CSource.Reserve

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def source := cTree! "verify.c" "rs_reserve_transaction" ["-D_FORTIFY_SOURCE=0"]
def maxWitness : Nat := cEnumValue! "RS_MAX_WITNESS"
def blockLimit : Nat := cEnumValue! "RS_BLOCK_COMPUTE_LIMIT"
def ticksPerUnit : Nat := cEnumValue! "RS_TICKS_PER_CU"

theorem source_eq : source = RestrictedC.Verifier.Walk.rsReserveTransaction.tree false :=
  RestrictedC.Verifier.Walk.rs_reserve_transaction_source

end RegScript.CSource.Reserve
