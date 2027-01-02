import Execution.Audit

/-! Word indices in the linked text. Each instruction proof uses its
function's entry plus a local offset. ReleaseImage checks the four
public entries against the linked addresses. -/
namespace RegScript.RV64.SailProof.ZstdPC

abbrev size : Nat := 9201
abbrev readPrefix : Nat := 9221
abbrev raw : Nat := 9310
abbrev decode : Nat := 9348
abbrev paged : Nat := 9490
abbrev plan : Nat := 9540
abbrev block : Nat := 9592
abbrev emit : Nat := 11078
abbrev table : Nat := 11456
abbrev advance : Nat := 11528
abbrev copy : Nat := 11547
abbrev readFse : Nat := 11770
abbrev buildFse : Nat := 11963

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdPC
