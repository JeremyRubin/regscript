/-! Restricted source-selector, operand and signature-site operations.
A selector dispatches to a register read, a borrowed constant span, a
context-dependent ordinal or the declared-bank reader. -/
namespace RegScript.RestrictedC

inductive SourceRule where
  | small (first last : Nat)
  | zeros (first last : Nat)
  | ordinal (tag : Nat)
  | bank (first last : Nat)

structure SourceProgram where
  small : List UInt8
  zeros : Nat
  rules : List SourceRule

def sourceProgram : SourceProgram where
  small := (List.range 16).map Nat.toUInt8
  zeros := 15
  rules := [.small 0x10 0x1f, .zeros 0x20 0x2f, .ordinal 0x30, .bank 0x40 0x7f]

/-- Every borrowed immediate is in bounds. An ordinal outside a loop
falls through to failure because it cannot be a bank selector. -/
theorem source_ranges : ∀ rule ∈ sourceProgram.rules, match rule with
    | .small lo hi => lo ≤ hi ∧ hi - lo < sourceProgram.small.length
    | .zeros lo hi => lo ≤ hi ∧ hi - lo ≤ sourceProgram.zeros
    | .ordinal tag => tag < 0x40
    | .bank lo hi => 0x40 ≤ lo ∧ lo ≤ hi := by
  simp [sourceProgram] <;> decide

inductive Borrow (registers : Nat) where
  | reg (r : Fin registers)
  | bytes (bs : List UInt8)
  | ordinal
  | bank
  | invalid

/-- Delay the ordinal and deque checks until the access is performed.
Only the register and constant cases need no execution context. -/
def SourceProgram.route (p : SourceProgram) (registers : Nat) (sel : UInt8) : Borrow registers :=
  let i := sel.toNat
  if h : i < registers then .reg ⟨i,h⟩
  else p.rules.foldr (fun rule next => match rule with
    | .small lo hi => if lo ≤ i ∧ i ≤ hi then .bytes ((p.small.drop (i-lo)).take 1) else next
    | .zeros lo hi => if lo ≤ i ∧ i ≤ hi then .bytes ((List.replicate p.zeros 0).take (i-lo)) else next
    | .ordinal tag => if i = tag then .ordinal else next
    | .bank lo hi => if lo ≤ i ∧ i ≤ hi then .bank else next) .invalid

private def hex (n : Nat) := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

private def SourceRule.render : SourceRule → String
  | .small lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi}) *out = (RsSpan)" ++
      "{small + (selector - " ++ hex lo ++ "), 1};"
  | .zeros lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi}) *out = (RsSpan)" ++
      "{zeros, selector - " ++ hex lo ++ "u};"
  | .ordinal tag => s!"if (selector == {hex tag} && m->in_loop) *out = (RsSpan)" ++ "{&m->ordinal, 1};"
  | .bank lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi} && m->deques) " ++
      "return deque_source(m, selector, out);"

def rsSourceC := String.intercalate "\n" [
  "bool rs_source(Machine *m, uint8_t selector, RsSpan *out)", "{",
  "    static const uint8_t small[] = {" ++ String.intercalate ", " (sourceProgram.small.map toString) ++ "};",
  s!"    static const uint8_t zeros[{sourceProgram.zeros}] = " ++ "{0};",
  "    if (selector < RS_REGISTERS) return read_cell(m, selector, out);",
  "    " ++ String.intercalate "\n    else " (sourceProgram.rules.map SourceRule.render),
  "    else return false;", "    return true;", "}"]

/-- The byte action supplies the selector used by the source action.
Monadic bind propagates a failed read without an operand access. -/
inductive OperandStep : Type → Type where
  | read : OperandStep UInt8
  | resolve (tag : OperandStep UInt8) : OperandStep (List UInt8)

def operandProgram := OperandStep.resolve .read

def OperandStep.eval [Monad m] (byte : m UInt8) (source : UInt8 → m (List UInt8)) :
    OperandStep α → m α
  | .read => byte
  | .resolve tag => tag.eval byte source >>= source

private def OperandStep.render : OperandStep α → String
  | .read => "rs_byte(r, &selector)"
  | .resolve tag => tag.render ++ " && rs_source(m, selector, out)"

def rsOperandC := String.intercalate "\n" [
  "bool rs_operand(Machine *m, Reader *r, RsSpan *out)", "{", "    uint8_t selector;",
  "    return " ++ operandProgram.render ++ ";", "}"]

inductive SiteWrite where
  | setPosition
  | setFlags (value : UInt8)

def selectSiteProgram : List SiteWrite := [.setPosition, .setFlags 0]

def runSite (ops : List SiteWrite) (position site : UInt32) (flags : UInt8) : UInt32 × UInt8 :=
  if site != position then
    ops.foldl (fun s op => match op with
      | .setPosition => (position, s.2)
      | .setFlags n => (s.1, n)) (site, flags)
  else (site, flags)

private def SiteWrite.render : SiteWrite → String
  | .setPosition => "        m->site = position;"
  | .setFlags n => s!"        m->cached_flags = {n};"

def rsSelectSiteC := String.intercalate "\n" (
  ["void rs_select_site(Machine *m, uint32_t position)", "{", "    if (m->site != position) {"] ++
  selectSiteProgram.map SiteWrite.render ++ ["    }", "}"])

end RegScript.RestrictedC
