import RegScript.CSourceBaseFrameCoverage
import RegScript.CSourceProgramSimulation
import RegScript.CSourcePolicyExecCoverage
import RegScript.NativeExecuteScannedWindows
import RegScript.PolicyFrameKind

namespace RegScript.CSource.ProgramSimulation
open VM Wire MixedExec Native.Execute

private theorem policy_frame {h : UInt8} {input args rest : Bytes} (family : h.toNat / 16 = 11)
    (parsed : frame h input = some (.op args rest)) : Supported h args ∨ SigSite.LayoutForm h args := by
  obtain ⟨rfl⟩ : input = args ++ rest := frame_partitions h input _ parsed
  cases args with
  | nil => exact (CPolicyFrame.op_has_kind family parsed rfl).elim
  | cons kind args =>
    by_cases site : kind = 0x1b
    · subst kind
      obtain ⟨rfl,⟨sel,direct,rfl⟩ | ⟨reg,rfl⟩⟩ := PolicyExec.Coverage.sigSite_frame family parsed
      · by_cases here : sel = 0xff
        · subst sel; exact .inr .here
        · exact .inl (.sigSite sel rfl here direct)
      · exact .inr (.save reg)
    · exact .inl (.policy kind args family (PolicyExec.Coverage.of_frame family site parsed))

/-- Successful preflight supplies every opcode case and every nested window
needed by the physical simulation, for arbitrary program bytes. -/
theorem covered_of_scan {wire : Bytes} {code : List Instr} (parsed : scan wire = .program code) :
    Covered wire := by
  intro pc hi win h tail bytes
  exact win.covered parsed (fun k args => Supported k args ∨ SigSite.LayoutForm k args) (by
    intro k input args rest fr
    by_cases family : k.toNat / 16 = 11
    · exact policy_frame family fr
    · exact Or.inl (supported_of_base_frame k input args rest family fr)) bytes

end RegScript.CSource.ProgramSimulation
