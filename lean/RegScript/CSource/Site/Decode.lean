import RegScript.CSource.Clang.Declarations
import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.Walk

namespace RegScript.CSource.SignatureSite
open RestrictedC.Verifier (Expr Stmt Program)
open RestrictedC.Verifier.Walk (signatureSite importedSignatureSite signature_site_source)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

structure Plan where
  layout : UInt8 → Bool
  save : UInt8 → Bool
  badRegister : Nat → Bool
  divisor : Nat
  overflow : Nat → Bool
  pack : UInt32 → List UInt8
  tooLong : Nat → Bool
  append : UInt32 → UInt8 → UInt32

private def reject : Stmt → Option Expr
  | .branch e (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent => some e
  | _ => none

private def fetch (name : String) : Expr → Bool
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
      (.fn "rs_byte" "_Bool (Reader *, uint8_t *)")) [.load (.param "r" "Reader *"),
        .unary "&" "uint8_t *" (.var x "uint8_t")]) => x == name
  | _ => false

private def selector : Expr → Option (UInt8 → Bool)
  | .op "||" "int" x y => do
    let left ← selector x
    let right ← selector y
    return fun s => left s || right s
  | .op "==" "int" (.convert .integral "int" (.load (.var "selector" "uint8_t"))) (.enumVal name) => do
    let n ← match name with
      | "SIGSITE_HERE" => some (cEnumValue! "SIGSITE_HERE")
      | "SIGSITE_SAVE" => some (cEnumValue! "SIGSITE_SAVE")
      | _ => none
    return fun s => s.toNat == n
  | _ => none

private def upper (op : String) (n : Nat) : Option (Nat → Bool) :=
  match op with
  | ">=" => some fun i => decide (i ≥ n)
  | ">" => some fun i => decide (i > n)
  | _ => none

private def destination : Expr → Option (Nat → Bool)
  | .op "&&" "int" (.convert .integral "int" (.load (.var "save" "_Bool"))) (.op "||" "int" read
      (.op op "int" (.convert .integral "int" (.load (.var "dst" "uint8_t"))) (.enumVal "RS_REGISTERS"))) => do
    guard (fetch "dst" read)
    upper op (cEnumValue! "RS_REGISTERS")
  | _ => none

private def charge : Expr → Option Nat
  | .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, size_t)"
      (.fn "debit" "_Bool (Machine *, size_t)")) [.load (.param "m" "Machine *"),
      .call "size_t" (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))
        [.load (.dot "len" "size_t" (.param "program" "RsSpan")),.convert .integral "size_t" (.num d "int")]]) => do
    guard (d > 0)
    return d
  | _ => none

private def query : Expr → Option (Nat → Bool)
  | .op "||" "int" (.op "!=" "int" (.convert .integral "unsigned int" (.call "Outcome"
      (.convert .function "Outcome (*)(Machine *, RsSpan, _Bool, Layout *)"
        (.fn "walk" "Outcome (Machine *, RsSpan, _Bool, Layout *)"))
      [.load (.param "m" "Machine *"),.load (.param "program" "RsSpan"),.convert .truth "_Bool" (.num 1 "int"),
        .unary "&" "Layout *" (.var "layout" "Layout")])) (.convert .integral "unsigned int" (.enumVal "COMPLETE")))
      (.op op "int" (.load (.dot "result" "uint64_t" (.var "layout" "Layout")))
        (.convert .integral "uint64_t" (.num n "unsigned int"))) => upper op n
  | _ => none

private def octet : Expr → Option (UInt32 → UInt8)
  | .cast .integral "uint8_t" (.op ">>" "uint32_t" (.load (.var "site" "uint32_t")) (.num n "int")) => do
    guard (n < 32)
    return fun site => (site >>> n.toUInt32).toUInt8
  | .cast .integral "uint8_t" (.load (.var "site" "uint32_t")) => some UInt32.toUInt8
  | _ => none

private def output : Stmt → Option (UInt32 → List UInt8)
  | .branch (.load (.var "save" "_Bool")) (.block [
      .declare [⟨"out","uint8_t[4]",some (.init "uint8_t[4]" [a,b,c,d]),none,false⟩],write]) .absent => do
    let .unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
        (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)")) [.load (.param "m" "Machine *"),
        .convert .integral "unsigned int" (.load (.var "dst" "uint8_t")),
        .load (.literal "RsSpan" (.init "RsSpan" [.convert .noop "const uint8_t *"
          (.convert .array "uint8_t *" (.var "out" "uint8_t[4]")),
          .sizeOfExpr (.group (.var "out" "uint8_t[4]"))]))]) ← reject write | none
    let high ← octet a
    let middle ← octet b
    let low ← octet c
    let last ← octet d
    return fun site => [high site,middle site,low site,last site]
  | _ => none

private def source : Expr → Option (Nat → Bool)
  | .op "||" "int" (.unary "!" "int" (.call "_Bool" (.convert .function "_Bool (*)(Machine *, uint8_t, RsSpan *)"
      (.fn "rs_source" "_Bool (Machine *, uint8_t, RsSpan *)")) [.load (.param "m" "Machine *"),
        .load (.var "selector" "uint8_t"),.unary "&" "RsSpan *" (.var "value" "RsSpan")]))
      (.op op "int" (.load (.dot "len" "size_t" (.var "value" "RsSpan")))
        (.convert .integral "size_t" (.num n "int"))) => upper op n
  | _ => none

private def loop : Stmt → Option (UInt32 → UInt8 → UInt32)
  | .forLoop (.declare [⟨"i","size_t",some (.convert .integral "size_t" (.num 0 "int")),none,false⟩])
      (.op "<" "int" (.load (.var "i" "size_t")) (.load (.dot "len" "size_t" (.var "value" "RsSpan"))))
      (.unary "++" "size_t" (.var "i" "size_t")) (.eval (.op "=" "uint32_t" (.var "site" "uint32_t")
        (.op "|" "uint32_t" (.op "<<" "uint32_t" (.load (.var "site" "uint32_t")) (.num bits "int"))
          (.convert .integral "uint32_t" (.convert .unqual "uint8_t" (.index "const uint8_t"
            (.load (.dot "data" "const uint8_t *" (.var "value" "RsSpan"))) (.load (.var "i" "size_t")))))))) => do
    guard (bits < 32)
    return fun w b => (w <<< bits.toUInt32) ||| b.toUInt32
  | _ => none

/-- Both paths initialize the same local before the single cache update.
Only SAVE reads a destination and writes the four-byte span. -/
def decode : Program → Option Plan
  | ⟨"signature_site","_Bool","static ",[⟨"m","Machine *",none,none,false⟩,⟨"r","Reader *",none,none,false⟩,
      ⟨"program","RsSpan",none,none,false⟩,⟨"offset","uint32_t",none,none,false⟩,
      ⟨"ordinals","const uint8_t *",none,none,false⟩],
      .block [.declare [⟨"selector","uint8_t",none,none,false⟩],first,
        .declare [⟨"site","uint32_t",some (.convert .integral "uint32_t" (.num 0 "int")),none,false⟩],
        .branch test (.block [
          .declare [⟨"dst","uint8_t",some (.convert .integral "uint8_t" (.num 0 "int")),none,false⟩],
          .declare [⟨"save","_Bool",some (.convert .truth "_Bool" save),none,false⟩],dst,pay,
          .declare [⟨"layout","Layout",some (.init "Layout" [.load (.param "offset" "uint32_t"),
            .load (.param "ordinals" "const uint8_t *"),.zero "uint64_t",.zero "uint64_t",.zero "uint64_t[4]",
            .zero "uint8_t[4]"]),none,false⟩],walk,
          .eval (.op "=" "uint32_t" (.var "site" "uint32_t")
            (.cast .integral "uint32_t" (.load (.dot "result" "uint64_t" (.var "layout" "Layout"))))),put])
          (.block [.declare [⟨"value","RsSpan",none,none,false⟩],get,accumulate]),
        .eval (.call "void" (.convert .function "void (*)(Machine *, uint32_t)"
          (.fn "rs_select_site" "void (Machine *, uint32_t)"))
          [.load (.param "m" "Machine *"),.load (.var "site" "uint32_t")]),
        .ret (.convert .truth "_Bool" (.num 1 "int"))]⟩ => do
    guard (fetch "selector" (← reject first))
    return ⟨← selector test,← selector save,← destination (← reject dst),← charge (← reject pay),
      ← query (← reject walk),← output put,← source (← reject get),← loop accumulate⟩
  | _ => none

private def body : Option Program := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (Clang.read importedSignatureSite))

private theorem parsed : Clang.read importedSignatureSite = body := by rfl

def plan := (body.bind decode).get (by rfl)

theorem round_trip : (Clang.read (signatureSite.tree false)).bind decode = some plan := by
  rw [← signature_site_source,parsed]
  exact (Option.some_get _).symm

end RegScript.CSource.SignatureSite
