import RegScript.CSourceFrontend

namespace RegScript.CSource.LZ4

/-- Pin the refinement proof to the definitions in the compiled codec. -/
def beginSource : String := cLZ4Function! "rs_lz4_begin"
def pullSource : String := cLZ4Function! "rs_lz4_pull"

theorem begin_source_present : beginSource.length > 0 := by native_decide
theorem pull_source_present : pullSource.length > 0 := by native_decide

end RegScript.CSource.LZ4
