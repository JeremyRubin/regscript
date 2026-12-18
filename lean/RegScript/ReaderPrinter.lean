import RegScript.ReaderPrograms

/-! Source formatting for the checked-in reader functions. The proof
modules import ReaderPrograms directly and never call this printer. -/
namespace RegScript.RestrictedC

private def Op.symbol : Op → String
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .band => "&"
  | .shl => "<<"
  | .shr => ">>"

private def Comparison.symbol : Comparison → String
  | .lt => "<"
  | .gt => ">"
  | .eq => "=="
  | .ne => "!="

private def Scalar.render (name : α → String) (nested : Bool) : Scalar α → String
  | .lit n => toString n
  | .var v => name v
  | .to32 e => "(uint32_t)" ++ e.render name true
  | .bin op l r =>
    let s := s!"{l.render name true} {op.symbol} {r.render name true}"
    if nested then "(" ++ s ++ ")" else s

private def Test.render (name : α → String) : Test α → String
  | .both l r => l.render name ++ " && " ++ r.render name
  | .cmp op l r => s!"{l.render name true} {op.symbol} {r.render name true}"

private def Load.render : Load → String
  | .le16 => "le16(p)"
  | .byte => "*p"

private def SlotProgram.render (p : SlotProgram) : String :=
  let arg : PageArg → String := fun | .page => "page" | .slots => "SLOTS"
  let field : Field → String := fun | .bit => "bit" | .word => "word"
  let bit := fun (_ : Unit) => "bit"
  String.intercalate "\n" [
    "static unsigned page_slot(const Output *out, unsigned page)",
    "{",
    s!"    if ({p.direct.render arg}) return {p.early.render arg false};",
    s!"    unsigned bit = {p.bit.render arg false};",
    s!"    const uint8_t *p = out->tape + {p.offset.render bit false};",
    s!"    unsigned word = {p.condition.render bit} ? {p.yes.render} : {p.no.render};",
    s!"    return {p.result.render field false};",
    "}"]

private def digitName : Digit → String
  | .shift => "shift"
  | .byte => "byte"

private def Body.render (indent : String) : Body → List String
  | .rejectIf t next =>
    s!"{indent}if ({t.render digitName}) return false;" :: next.render indent
  | .insert e next =>
    s!"{indent}value |= {e.render digitName false};" :: next.render indent
  | .whenTrue t body =>
    [s!"{indent}if ({t.render digitName}) " ++ "{"] ++
    body.render (indent ++ "    ") ++ [indent ++ "}"]
  | .accept => [indent ++ "*out = value;", indent ++ "return true;"]

private def ReaderProgram.render (p : ReaderProgram) : String :=
  String.intercalate "\n" ([
    "bool rs_uleb32(Reader *r, uint32_t *out)",
    "{",
    s!"    uint32_t value = {p.initial};",
    s!"    for (unsigned shift = {p.first}; shift <= {p.last}; shift += {p.step}) " ++ "{",
    "        uint8_t byte;",
    "        if (!rs_byte(r, &byte)) return false;"] ++
    p.body.render "        " ++ ["    }", "    return false;", "}"])

def pageSlotC := pageSlot.render
def uleb32C := uleb32.render

end RegScript.RestrictedC
