import Link.Image

/-! Recover the destination and scratch-register effect of a linked
AUIPC t1 and JALR zero pair without fixing either immediate. -/
namespace RegScript.RV64.SailProof.Link

def tailTarget (code : List Insn) (source : Nat) : Option Nat :=
  match code[source]?, code[source+1]? with
  | some (.mk .auipc 6 0 hi), some (.mk .jalr 0 6 lo) =>
    some (jalrTarget (auipc (address source) hi) lo)
  | _, _ => none

theorem tailJump {code : List Insn} {source dest : Nat}
    (target : tailTarget code source = some (address dest)) :
    ∃ upper, ∀ w, runSegment code rv 2 source w = .tail (address dest) (put w 6 upper) := by
  unfold tailTarget at target
  split at target
  · rename_i hi lo first second
    let upper := auipc (address source) hi
    have found : jalrTarget upper lo = address dest := Option.some.inj target
    refine ⟨upper, fun w => ?_⟩
    rw [runSegment, first]
    change runSegment code rv 1 (source+1) (put w 6 upper) = _
    rw [runSegment, second]
    change dispatch code.length (jalrTarget upper lo) (put w 6 upper) (runSegment code rv 0) = _
    rw [found, dispatch_zero]
  contradiction

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
