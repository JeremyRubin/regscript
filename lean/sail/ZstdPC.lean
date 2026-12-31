import Execution.Audit

/-! Word indices in the linked text. Each instruction proof uses its
function's entry plus a local offset. ReleaseImage checks the four
public entries against the linked addresses. -/
namespace RegScript.RV64.SailProof.ZstdPC

abbrev size : Nat := 8709
abbrev readPrefix : Nat := 8729
abbrev raw : Nat := 8818
abbrev decode : Nat := 8856
abbrev paged : Nat := 8998
abbrev plan : Nat := 9048
abbrev block : Nat := 9100
abbrev emit : Nat := 10586
abbrev table : Nat := 10964
abbrev advance : Nat := 11036
abbrev copy : Nat := 11055
abbrev readFse : Nat := 11278
abbrev buildFse : Nat := 11471

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdPC
