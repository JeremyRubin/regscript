/-! Join two little-endian pieces in an unsigned 32-bit result. Offsets
are in bytes, even for the two calls to the half-word reader. -/
namespace RegScript.RestrictedC

inductive WordPart where | byte | half

def WordPart.bytes : WordPart → Nat
  | .byte => 1
  | .half => 2

def WordPart.bits (part : WordPart) := 8 * part.bytes

structure JoinedWord (part : WordPart) where
  low : Fin (part.bytes + 1)
  high : Fin (part.bytes + 1)

def le16Program : JoinedWord .byte := ⟨0, 1⟩
def le32Program : JoinedWord .half := ⟨0, 2⟩

private def JoinedWord.join (p : JoinedWord part) (read : Nat → Nat) :=
  read p.low ||| (read p.high <<< part.bits)

def JoinedWord.eval (p : JoinedWord part) (byte : Nat → Nat) : Nat :=
  p.join fun i => match part with
    | .byte => byte i
    | .half => le16Program.join fun j => byte (i + j)

/-- With two backed pieces the selected reads fit, including the final
byte of each subread. The high part is always shifted within uint32_t. -/
theorem JoinedWord.bounds (p : JoinedWord part) :
    p.low.val + part.bytes ≤ 2 * part.bytes ∧
    p.high.val + part.bytes ≤ 2 * part.bytes ∧ part.bits < 32 := by
  have := p.low.isLt
  have := p.high.isLt
  refine ⟨by omega, by omega, ?_⟩
  cases part <;> decide

private def JoinedWord.render (p : JoinedWord part) (name : String) : String :=
  let piece := fun (high : Bool) (i : Nat) => match part with
    | .byte => (if high then "(uint32_t)" else "") ++ s!"p[{i}]"
    | .half => if i == 0 then "le16(p)" else s!"le16(p + {i})"
  String.intercalate "\n" [
    s!"static uint32_t {name}(const uint8_t *p)", "{",
    s!"    return {piece false p.low} | ({piece true p.high} << {part.bits});", "}"]

def le16C := le16Program.render "le16"
def le32C := le32Program.render "le32"

inductive WordArg where | a | b

structure UnsignedSelect where
  left : WordArg
  right : WordArg
  yes : WordArg
  no : WordArg

def smallerProgram : UnsignedSelect := ⟨.a, .b, .a, .b⟩

def UnsignedSelect.eval (p : UnsignedSelect) (a b : Nat) :=
  let arg : WordArg → Nat := fun | .a => a | .b => b
  if arg p.left < arg p.right then arg p.yes else arg p.no

def smallerC :=
  let name : WordArg → String := fun | .a => "a" | .b => "b"
  let p := smallerProgram
  String.intercalate "\n" [
    "static unsigned smaller(unsigned a, unsigned b)", "{",
    s!"    return {name p.left} < {name p.right} ? {name p.yes} : {name p.no};", "}"]

end RegScript.RestrictedC
