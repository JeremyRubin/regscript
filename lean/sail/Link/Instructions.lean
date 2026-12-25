import Link.Arithmetic
import Link.Data
import Link.Control

/-! Close the instruction premise of linked simulation for every
successful translation, independent of the input registers or PC. -/
namespace RegScript.RV64.SailProof.Link

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions LeanRV64D.Functions.Flat

noncomputable section

theorem instruction_sound {pc : Nat} {i : Insn} {op : instruction}
    (h : toSail pc i = some op) : Sound pc i op := by
  obtain ⟨tag, d, a, b⟩ := i
  cases tag
  case ret => exact ret_sound h
  case tail => exact tail_sound h
  case jump => exact jump_sound h
  case jal => exact jal_sound h
  case jalr => exact jalr_sound h
  case lui => exact lui_sound h
  case auipc => exact auipc_sound h
  case illegal =>
    unpackOperands
    obtain ⟨_, _, impossible⟩ := h
    contradiction
  all_goals
    first
    | exact branch_sound rfl h
    | exact load_sound rfl h
    | exact store_sound rfl h
    | exact immediate_sound rfl h
    | exact shift_sound rfl h
    | exact binary_sound rfl h

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
