import RegScript.CSource.Header.BaseRead
import RegScript.Verifier.Source.BankScan

namespace RegScript.CSource.HeaderBankRead
open RestrictedC.Verifier (Expr Program)
open RestrictedC.Verifier.Walk (importedScanDequeOp)

set_option maxRecDepth 8192

structure Rules where
  explicitId : Nat → Bool
  immediate : Nat → Bool
  upperByte : UInt8 → Bool
  cursor : UInt8 → Bool
  shortAge : UInt8 → Bool

/-- The kind argument is a promoted byte. Each comparison is unsigned.
Check the shift before interpreting the high-nibble test. -/
private def predicate : Expr → Option (Nat → Bool)
  | .op "&&" "int" x y => do
    let a ← predicate x
    let b ← predicate y
    return fun k => a k && b k
  | .op ">=" "int" (.load (.param "kind" "unsigned int"))
      (.convert .integral "unsigned int" (.num n "int")) => do
    guard (n < 2^31)
    return fun k => decide (k ≥ n)
  | .op "!=" "int" (.load (.param "kind" "unsigned int"))
      (.convert .integral "unsigned int" (.num n "int")) => do
    guard (n < 2^31)
    return fun k => k != n
  | .op "!=" "int" (.op ">>" "unsigned int" (.load (.param "kind" "unsigned int")) (.num s "int"))
      (.convert .integral "unsigned int" (.num n "int")) => do
    guard (s < 32 && n < 2^31)
    return fun k => (k >>> s) != n
  | _ => none

private def explicit : Expr → Option (Nat → Bool)
  | .op "&&" "int" condition (.unary "!" "int" read) => do
    guard (BaseScan.byteRead "bank" (.convert .integral "int" read))
    predicate condition
  | _ => none

private def word (name : String) : Expr → Bool
  | .convert .integral "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint32_t *)"
      (.fn "rs_uleb32" "_Bool (Reader *, uint32_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint32_t *" (.var dest "uint32_t")]) => dest == name
  | _ => false

private def cursorRead : Expr → Bool
  | .op "&&" "int" (.op "&&" "int" (.op "&&" "int" first second)
      (.convert .integral "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"
          (.fn "rs_cursor" "_Bool (Deques *, uint32_t, uint32_t, unsigned int *, uint64_t *)"))
        [.load (.arrow "deques" "Deques *" (.load (.param "m" "Machine *"))),
         .load (.var "selector" "uint32_t"),.load (.var "distance" "uint32_t"),
         .unary "&" "unsigned int *" (.var "bound" "unsigned int"),.convert .nullPtr "uint64_t *" .null])))
      (.op "==" "int" (.load (.var "bound" "unsigned int"))
        (.convert .integral "unsigned int" (.load (.var "bank" "uint8_t")))) =>
    word "selector" first && word "distance" second
  | _ => false

private def upperByte : Expr → Option (UInt8 → Bool)
  | .op "&&" "int"
      (.op ">=" "int" (.convert .integral "int" (.load (.var "age" "uint8_t"))) (.num lo "int"))
      (.op "<=" "int" (.convert .integral "int" (.load (.var "age" "uint8_t"))) (.num hi "int")) => do
    guard (lo ≤ hi && hi < 256)
    return fun age => decide (lo ≤ age.toNat ∧ age.toNat ≤ hi)
  | _ => none

private def ageTest : Expr → Option (UInt8 → Bool)
  | .op "||" "int"
      (.op "!=" "int" (.convert .integral "int" (.load (.var "age" "uint8_t"))) (.num n "int"))
      (.convert .integral "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, uint32_t *)"
        (.fn "rs_uleb32" "_Bool (Reader *, uint32_t *)"))
        [.load (.param "r" "Reader *"),.unary "&" "uint32_t *" (.var "distance" "uint32_t")])) => do
    guard (n < 2^31)
    return fun age => age.toNat != n
  | _ => none

def decode : Program → Option Rules
  | ⟨"scan_deque_op","_Bool","static ",[⟨"m","Machine *",none,none,false⟩,
      ⟨"r","Reader *",none,none,false⟩,⟨"kind","unsigned int",none,none,false⟩],
      .block [
        .declare [⟨"bank","uint8_t",some (.convert .integral "uint8_t"
          (.op "&" "unsigned int" (.load (.param "kind" "unsigned int"))
            (.convert .integral "unsigned int" (.num 15 "int")))),none,false⟩],
        .branch check (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
        .branch plain (.ret (.convert .truth "_Bool" (.num 1 "int"))) .absent,
        .declare [⟨"age","uint8_t",none,none,false⟩],
        .declare [⟨"distance","uint32_t",none,none,false⟩],
        .branch (.unary "!" "int" read) (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
        .branch upper (.ret take) .absent,
        .branch (.op "==" "int" (.convert .integral "int" (.load (.var "age" "uint8_t"))) (.num marker "int"))
          (.block [.declare [⟨"bound","unsigned int",none,none,false⟩],
                   .declare [⟨"selector","uint32_t",none,none,false⟩],
                   .ret (.convert .truth "_Bool" move)]) .absent,
        .ret (.convert .truth "_Bool" result)]⟩ => do
    guard (BaseScan.byteRead "age" (.convert .integral "int" read))
    let .num 1 "int" ← BaseScan.skipLength (.convert .integral "int" take) | none
    guard (marker < 256 && cursorRead move)
    return ⟨← explicit check,← predicate plain,← upperByte upper,fun a => a == marker.toUInt8,← ageTest result⟩
  | _ => none

def rules := ((Clang.read importedScanDequeOp).bind decode).get (by rfl)

theorem round_trip :
    (Clang.read (RestrictedC.Verifier.Walk.scanDequeOp.tree false)).bind decode = some rules := by
  rw [← RestrictedC.Verifier.Walk.scan_deque_op_source]
  exact (Option.some_get _).symm

/-- The explicit ID threshold and the two individual age exceptions
are separate tests in C. The first exception coincides with the threshold. -/
theorem fields : rules = ⟨fun k => decide (k ≥ 160),
    fun k => (k >>> 4) != 4 && k != 160 && k != 166,
    fun age => decide (240 ≤ age.toNat ∧ age.toNat ≤ 247),
    fun age => age == 248,fun age => age.toNat != 255⟩ := by rfl

end RegScript.CSource.HeaderBankRead
