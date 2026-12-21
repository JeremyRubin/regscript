import RegScript.RVLinkedImages
import RegScript.RVFrame
import RegScript.RVRam

namespace RegScript.RVCopyLiterals
open RV64

def code := loadLinked copyLiteralsBytes 0

theorem code_length : code.length = 163 := by decide +kernel

end RegScript.RVCopyLiterals
