import RegScript.Nano.Walk.Value

namespace RegScript.NanoBase.WalkCurve
open OperandFrame ControlBranch

/-- The curve selector and six maximum-width parameters persist across
calls. The adjacent three operand rows are private to BIP340SCHNORRVERIFY. -/
abbrev width := (8+6*66*8)+(3*Width)

def mode (t : Layout width m) := t.inside (Layout.slice 0 (by decide) : Layout 8 width)
def parameters (t : Layout width m) := t.inside (Layout.slice 8 (by decide) : Layout (6*66*8) width)
def argument (t : Layout width m) (i : Fin 3) := t.inside
  (Layout.slice (8+6*66*8+i.val*Width) (by have := i.isLt;change _+_ * 4171+4171≤15689;omega) : Layout Width width)

/-- Modes zero and one select the two named curves. An explicit curve
of width w has mode 1+w and stores its six contiguous big-endian fields. -/
def setMode (t : Layout width m) (v : Nat) : Body m :=
  (mode t).link (Product.constant fun i => v.testBit i.val)
def init (t : Layout width m) : Body m := setMode t 1

theorem setMode_eq (t : Layout width m) (v : Nat) (f : Frame m) :
    run (setMode t v) f=some ((mode t).put f fun i => v.testBit i.val) := by
  rw [setMode,Layout.link_eq,Product.constant_eq];rfl

theorem init_eq (t : Layout width m) (f : Frame m) :
    run (init t) f=some ((mode t).put f fun i => (1:Nat).testBit i.val) := setMode_eq .. 

end RegScript.NanoBase.WalkCurve
