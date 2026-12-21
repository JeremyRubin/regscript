import RegScript.WalkerStep

namespace RegScript.Native
open VM Wire

/-- A physical execution interval is a suffix or arm of the original code.
Only traversing a REPEAT introduces a supplied ordinal. -/
inductive Interval (root : List Instr) : List Instr → List Nat → Prop
  | top : Interval root root []
  | rest (p : Interval root (i :: tail) ords) : Interval root tail ords
  | yes (p : Interval root (.branch sel yesCode noCode :: tail) ords) : Interval root yesCode ords
  | no (p : Interval root (.branch sel yesCode noCode :: tail) ords) : Interval root noCode ords
  | body (p : Interval root (.loop count len code :: tail) ords) (j : Nat) (fits : j < 256) :
      Interval root code (j :: ords)

end RegScript.Native
