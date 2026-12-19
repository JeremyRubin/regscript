import RegScript.CSource.Walk.Driver
import RegScript.CSource.Walk.Evaluation

namespace RegScript.CSource.Walk

/-- The definition flag is passed to the header service. The separate
frame and ordinal arrays preserve all prior, possibly absent, slots. -/
def start (wire : Bytes) (scratch : Driver.Scratch) (payload : μ) : Step.State μ :=
  ⟨initial.position, wire.length.toUInt64, initial.depthAndLoops, initial.depthAndLoops,
    scratch, false, 0, ⟨0,fun _ => none,fun _ => none,fun _ => none,0,0⟩, payload⟩

theorem start_eq (wire : Bytes) (scratch : Driver.Scratch) (payload : μ) :
    start wire scratch payload =
      ⟨0,wire.length.toUInt64,0,0,scratch,false,0,
        ⟨0,fun _ => none,fun _ => none,fun _ => none,0,0⟩,payload⟩ := by
  unfold start
  rw [initial_eq]
  rfl

theorem definition_eq : initial.definition = false := by rw [initial_eq]; rfl

end RegScript.CSource.Walk
