import Execution.Audit

/-! Word indices in the linked text. Each instruction proof uses its
function's entry plus a local offset. ReleaseImage checks the four
public entries against the linked addresses. -/
namespace RegScript.RV64.SailProof.ZstdPC

abbrev size : Nat := 8700
abbrev readPrefix : Nat := 8720
abbrev raw : Nat := 8809
abbrev decode : Nat := 8847
abbrev paged : Nat := 8989
abbrev plan : Nat := 9039
abbrev block : Nat := 9091
abbrev emit : Nat := 10577
abbrev table : Nat := 10955
abbrev advance : Nat := 11027
abbrev copy : Nat := 11046
abbrev readFse : Nat := 11269
abbrev buildFse : Nat := 11462

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdPC
