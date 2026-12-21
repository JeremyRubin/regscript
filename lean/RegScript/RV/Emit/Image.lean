import RegScript.RVLinkedImages
import RegScript.RVFrame
import RegScript.RVRam

namespace RegScript.RVEmitLiterals
open RV64

def code := loadLinked emitLiteralsBytes 0

theorem code_length : code.length = 378 := by decide +kernel

end RegScript.RVEmitLiterals
