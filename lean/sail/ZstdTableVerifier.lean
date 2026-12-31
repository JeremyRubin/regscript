import RegScript.RV.Verifier.Indexed
import ZstdPC
import Verifier
import ZstdTableCode

/-! Check sequence_table and its two FSE transfers against release bytes. -/
namespace RegScript.RV64.SailProof

open Verifier ZstdOp

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem zstd_sequence_table : Table.Code code ZstdPC.table ZstdPC.buildFse := by
  constructor <;> intros
  all_goals first | rw [Indexed.replay_eq] | rw [Indexed.direct_eq]
  all_goals rfl

theorem zstd_sequence_reader : jalrTarget (auipc (address (ZstdPC.table+44)) 0) 0x438 = address ZstdPC.readFse :=
  by decide +kernel

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
