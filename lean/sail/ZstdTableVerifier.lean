import VerifierFetch
import ZstdTableCode

/-! Check sequence_table and its two FSE transfers against release bytes. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_sequence_table : Table.Code code 9091 9598 := by
  constructor
  all_goals first | (intro op w; rfl) | decide +kernel

theorem zstd_sequence_reader : jalrTarget (auipc (address (9091+44)) 0) 0x438 = address 9405 :=
  by decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
