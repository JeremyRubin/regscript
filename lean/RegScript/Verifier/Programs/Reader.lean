import RegScript.Verifier.IR

/-! Resident program access. The walk owns the bounds and logical
position. These operations and the checked cursor reads map offsets
to storage. -/
namespace RegScript.RestrictedC.Verifier.ProgramReader

private def reader := Expr.load (.param "r" "Reader *")
private def machine := Expr.load (.param "m" "Machine *")
private def base := Expr.load (.arrow "program_start" "const uint8_t *" machine)
private def bytes := Expr.arrow "bytes" "RsSpan" reader
private def data := Expr.dot "data" "const uint8_t *" bytes
private def pos := Expr.arrow "pos" sz reader
private def offset := Expr.load (.param "offset" sz)

private def invoke (p : Program) (args : List Expr) : Expr :=
  let tys := String.intercalate ", " (p.params.map Binding.ty)
  let sep := if p.result.toList.getLast? == some '*' then "" else " "
  let ty := p.result ++ sep
  .call p.result (.convert .function (ty ++ "(*)(" ++ tys ++ ")")
    (.fn p.name (ty ++ "(" ++ tys ++ ")"))) args

private def readByte (name : String) (index : Expr) : Program :=
  ⟨name, w8, "static inline ", [.named "r" "Reader *"],
    .block [.ret (.convert .unqual w8 (.index "const uint8_t" (.load data) index))]⟩

def peekByte := readByte "rs_peek" (.load pos)
def nextByte := readByte "rs_next" (.post "++" sz pos)

def address : Program :=
  ⟨"rs_reader_at", "const uint8_t *", "static inline ",
    [.named "r" "Reader *", .named "offset" sz],
    .block [.ret (.op "+" "const uint8_t *" (.load data) offset)]⟩

def readerAt (r index : Expr) := invoke address [r, index]

def absolute : Program :=
  ⟨"rs_program_position", w32, "static inline ",
    [.named "m" "Machine *", .named "r" "Reader *", .named "offset" sz],
    .block [.ret (.cast .integral w32 (.group (.op "-" "long" (readerAt reader offset) base)))]⟩

def borrow : Program :=
  ⟨"rs_program_range", "RsSpan", "static inline ",
    [.named "m" "Machine *", .named "start" sz, .named "length" sz],
    .block [.ret (.load (.literal "RsSpan" (.init "RsSpan" [
      .op "+" "const uint8_t *" base (.load (.param "start" sz)),
      .load (.param "length" sz)])))]⟩

def restore : Program :=
  let field := fun name => Expr.convert .unqual w32
    (.arrow name "const uint32_t" (.load (.param "saved" "const ReturnFrame *")))
  ⟨"rs_resume", "void", "static inline ",
    [.named "m" "Machine *", .named "r" "Reader *", .named "saved" "const ReturnFrame *"],
    .block [
      .eval (.op "=" "const uint8_t *" data (.op "+" "const uint8_t *" base (field "start"))),
      .eval (.op "=" sz (.dot "len" sz bytes) (.convert .integral sz (field "length"))),
      .eval (.op "=" sz pos (.convert .integral sz (field "resume")))]⟩

def programs := [peekByte, nextByte, address, absolute, borrow, restore]

def peek (r : Expr) := invoke peekByte [r]
def next (r : Expr) := invoke nextByte [r]
def position (m r index : Expr) := invoke absolute [m, r, index]
def range (m start length : Expr) := invoke borrow [m, start, length]
def resume (m r saved : Expr) := invoke restore [m, r, saved]

end RegScript.RestrictedC.Verifier.ProgramReader
