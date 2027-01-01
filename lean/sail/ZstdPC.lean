import Execution.Audit

/-! Word indices in the linked text. Each instruction proof uses its
function's entry plus a local offset. ReleaseImage checks the four
public entries against the linked addresses. -/
namespace RegScript.RV64.SailProof.ZstdPC

abbrev size : Nat := 8798
abbrev readPrefix : Nat := 8818
abbrev raw : Nat := 8907
abbrev decode : Nat := 8945
abbrev paged : Nat := 9087
abbrev plan : Nat := 9137
abbrev block : Nat := 9189
abbrev emit : Nat := 10675
abbrev table : Nat := 11053
abbrev advance : Nat := 11125
abbrev copy : Nat := 11144
abbrev readFse : Nat := 11367
abbrev buildFse : Nat := 11560

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdPC
