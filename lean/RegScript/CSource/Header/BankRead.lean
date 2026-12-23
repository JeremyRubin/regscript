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
  | .op "&&" "int" condition (.unary "!" "int"
      (.call "_Bool" (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
        (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
        [.load (.param "r" "Reader *"),.convert .integral "size_t" (.num 1 "int"),
         .convert .nullPtr "RsSpan *" .null])) => predicate condition
  | _ => none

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
  | ⟨"scan_deque_op","_Bool","static ",[⟨"r","Reader *",none,none,false⟩,⟨"kind","unsigned int",none,none,false⟩],
      .block [.branch check (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
        .branch plain (.ret (.convert .truth "_Bool" (.num 1 "int"))) .absent,
        .declare [⟨"age","uint8_t",none,none,false⟩],
        .declare [⟨"distance","uint32_t",none,none,false⟩],
        .branch (.unary "!" "int" read) (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent,
        .branch upper (.ret take) .absent,
        .ret (.convert .truth "_Bool" result)]⟩ => do
    guard (BaseScan.byteRead "age" (.convert .integral "int" read))
    let .num 1 "int" ← BaseScan.skipLength (.convert .integral "int" take) | none
    return ⟨← explicit check,← predicate plain,← upperByte upper,← ageTest result⟩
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
    fun age => decide (240 ≤ age.toNat ∧ age.toNat ≤ 247),fun age => age.toNat != 255⟩ := by rfl

end RegScript.CSource.HeaderBankRead
