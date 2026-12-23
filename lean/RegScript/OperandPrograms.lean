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

/-- The low nibble indexes the packed leaf's static zero spans. -/
def zeroLengths : List Nat := [0, 256, 2, 3, 4, 5, 6, 7, 8, 12, 16, 24, 32, 48, 64, 128]

def zeroLength (i : Nat) : Nat :=
  zeroLengths[i % 16]'(by change i % 16 < 16; omega)

theorem zeroLength_bound (i : Nat) : zeroLength i ≤ 256 := by
  have bound : ∀ j : Fin 16, zeroLengths[j.val]'j.isLt ≤ 256 := by decide
  exact bound ⟨i % 16, by omega⟩

def sourceProgram : SourceProgram where
  small := (List.range 16).map Nat.toUInt8
  zeros := 256
  rules := [.small 0x10 0x1f, .zeros 0x20 0x2f, .ordinal 0x30, .bank 0x40 0x7f]

def SourceRule.fits (p : SourceProgram) : SourceRule → Prop
  | .small lo hi => lo ≤ hi ∧ hi - lo < p.small.length
  | .zeros lo hi => lo ≤ hi ∧ hi - lo ≤ p.zeros ∧ 256 ≤ p.zeros
  | _ => True

theorem source_ranges : ∀ rule ∈ sourceProgram.rules, rule.fits sourceProgram := by
  simp [sourceProgram,SourceRule.fits] <;> decide

inductive Borrow (registers : Nat) where
  | reg (r : Fin registers)
  | array (data : List UInt8) (offset count : Nat)
  | ordinal
  | bank
  | invalid

def Borrow.valid : Borrow registers → Prop
  | .array data offset count => offset + count ≤ data.length
  | _ => True

/-- On declared leaves m->deques is nonnull. The ordinal condition
is part of the branch and may fall through when outside a loop. -/
def SourceRule.apply (p : SourceProgram) (i : Nat) (inLoop : Bool)
    (rule : SourceRule) (next : Borrow registers) : Borrow registers :=
  match rule with
  | .small lo hi => if lo ≤ i ∧ i ≤ hi then .array p.small (i-lo) 1 else next
  | .zeros lo hi => if lo ≤ i ∧ i ≤ hi then .array (List.replicate p.zeros 0) 0 (zeroLength i) else next
  | .ordinal tag => if i = tag ∧ inLoop then .ordinal else next
  | .bank lo hi => if lo ≤ i ∧ i ≤ hi then .bank else next

def SourceProgram.route (p : SourceProgram) (registers : Nat) (sel : UInt8)
    (inLoop : Bool) : Borrow registers :=
  let i := sel.toNat
  if h : i < registers then .reg ⟨i,h⟩
  else p.rules.foldr (SourceRule.apply p i inLoop) .invalid

theorem SourceProgram.route_valid (p : SourceProgram) (registers : Nat) (sel : UInt8) (inLoop : Bool)
    (fits : ∀ rule ∈ p.rules, rule.fits p) : (p.route registers sel inLoop).valid := by
  have safe (rules : List SourceRule) (ok : ∀ rule ∈ rules, rule.fits p) :
      (rules.foldr (SourceRule.apply p sel.toNat inLoop) (.invalid : Borrow registers)).valid := by
    induction rules with
    | nil => trivial
    | cons rule rest ih =>
      have first := ok rule (.head _)
      have later := ih (fun r h => ok r (.tail _ h))
      rw [List.foldr_cons]
      cases rule <;> simp only [SourceRule.fits] at first <;>
        simp only [SourceRule.apply] <;> split
      all_goals have bound := zeroLength_bound sel.toNat
      all_goals first | exact later | trivial | (simp [Borrow.valid]; omega)
  simp only [route]
  split
  · trivial
  · exact safe _ fits

private def hex (n : Nat) := "0x" ++ (String.ofList (Nat.toDigits 16 n)).toLower

private def SourceRule.render : SourceRule → String
  | .small lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi}) *out = (RsSpan)" ++
      "{small + (selector - " ++ hex lo ++ "), 1};"
  | .zeros lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi}) *out = (RsSpan)" ++
      "{zeros, m->deques ? lengths[selector & 15] : selector - " ++ hex lo ++ "u};"
  | .ordinal tag => s!"if (selector == {hex tag} && m->in_loop) *out = (RsSpan)" ++ "{&m->ordinal, 1};"
  | .bank lo hi => s!"if (selector >= {hex lo} && selector <= {hex hi} && m->deques) " ++
      "return deque_source(m, selector, out);"

def rsSourceC := String.intercalate "\n" [
  "bool rs_source(Machine *m, uint8_t selector, RsSpan *out)", "{",
  "    static const uint8_t small[] = {" ++ String.intercalate ", " (sourceProgram.small.map toString) ++ "};",
  s!"    static const uint8_t zeros[{sourceProgram.zeros}] = " ++ "{0};",
  "    static const uint16_t lengths[16] = {" ++ String.intercalate ", " (zeroLengths.map toString) ++ "};",
  "    if (selector < RS_REGISTERS) return read_cell(m, selector, out);",
  "    " ++ String.intercalate "\n    else " (sourceProgram.rules.map SourceRule.render),
  "    else return false;", "    return true;", "}"]

inductive OperandKind where
  | selector | span

/-- The read supplies the selector used by the resolver. A failed
byte read short-circuits before any source access. -/
inductive OperandStep : OperandKind → Type where
  | read : OperandStep .selector
  | resolve (tag : OperandStep .selector) : OperandStep .span

def operandProgram := OperandStep.resolve .read

def OperandStep.eval [Monad m] {α : Type} (byte : m UInt8) (source : UInt8 → m α) :
    OperandStep .span → m α
  | .resolve .read => byte >>= source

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

end RegScript.RestrictedC
