import WalkExecAssignMain

/-! A supported main either uses the initial register file throughout
  or starts with one literal MOVE. Its tail uses the assigned file. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

inductive MainRange (dir : ReleaseControl.Directory) : Prop where
  | sources : SourceRange (initialTest dir) [] 0 dir.main → MainRange dir
  | assign {b sel : UInt8} {bs : List UInt8} :
      dir.main = b::0x15::sel::bs → b.toNat / 16 = 11 → b.toNat % 16 < 15 →
      16 ≤ sel.toNat → sel.toNat < 32 →
      SourceRange (assignTest dir b sel) [] 0 bs → MainRange dir

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
