import RegScript.CSource.Header.BaseRead
import RegScript.WalkControl

namespace RegScript.CSource.BaseScan
open RestrictedC.Verifier (Expr Stmt Program)

structure Switch where
  widths : List Nat
  cases : List (Nat × Arm)
  result : Bool → Driver.Status

private def width : Expr → Option Nat
  | .zero "const uint8_t" => some 0
  | .convert .integral "uint8_t" (.num n "int") => some n.toUInt8.toNat
  | _ => none

/-- Clang places the default initializer before the positional entries.
Interior holes have explicit zeros. The trailing holes use the default. -/
private def fixedTable : Stmt → Option (List Nat)
  | .declare [⟨"fixed","const uint8_t[16]",some (.init "const uint8_t[16]"
      [.filling (.zero "const uint8_t" :: values)]),none,true⟩] => do
    guard (values.length ≤ 16)
    return (← values.mapM width) ++ List.replicate (16 - values.length) 0
  | _ => none

private def fixedWidth : Expr → Bool
  | .convert .unqual "uint8_t" (.index "const uint8_t"
      (.convert .array "const uint8_t *" (.var "fixed" "const uint8_t[16]"))
      (.load (.param "op" "unsigned int"))) => true
  | _ => false

private def fallback : Stmt → Option Unit
  | .fallback (.eval (.op "=" "_Bool" (.var "ok" "_Bool")
      (.convert .truth "_Bool" (.op "&&" "int" (.convert .integral "int" w) skip)))) => do
    guard (fixedWidth w && fixedWidth (← skipLength skip))
  | _ => none

private def special : Expr → Option Arm
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, unsigned int)"
      (.fn "skip_vector" "_Bool (Reader *, unsigned int)"))
      [.load (.param "r" "Reader *"),.convert .integral "unsigned int" (.num n "int")] => do
    guard (n < 2^32)
    return .vector n
  | .convert .truth "_Bool" (.op "&&" "int" read (.op "||" "int"
      (.op "!=" "int" (.convert .integral "int" (.load (.var "selector" "uint8_t"))) (.num tag "int"))
      (.op "&&" "int" length skip))) => do
    guard (tag < 256 && byteRead "selector" read && byteRead "length" length)
    let .load (.var "length" "uint8_t") ← skipLength skip | none
    return .equal tag.toUInt8
  | _ => none

private def casesOf (resolve : String → Option Nat) : List Stmt → Option (List (Nat × Arm))
  | .label (.enumVal label) (.eval (.op "=" "_Bool" (.var "ok" "_Bool") body)) :: .stop :: rest => do
    return (← resolve label,← special body) :: (← casesOf resolve rest)
  | [other,.stop] => do
    fallback other
    return []
  | _ => none

private def status : Expr → Option Driver.Status
  | .enumVal "COMPLETE" => some .complete
  | .enumVal "INVALID" => some .invalid
  | .enumVal "SUCCESS_MARKER" => some .marker
  | .enumVal "WALK_MORE" => some .more
  | _ => none

def decode (resolve : String → Option Nat) : Program → Option Switch
  | ⟨"scan_base","Outcome","static ",[⟨"r","Reader *",none,none,false⟩,⟨"op","unsigned int",none,none,false⟩],
      .block [table,.declare [⟨"selector","uint8_t",none,none,false⟩,⟨"length","uint8_t",none,none,false⟩],
        .declare [⟨"ok","_Bool",none,none,false⟩],
        .switch (.load (.param "op" "unsigned int")) (.block arms),
        .ret (.convert .integral "Outcome" (.cond "int"
          (.convert .integral "int" (.load (.var "ok" "_Bool"))) onSuccess onFailure))]⟩ => do
    let success ← status onSuccess
    let failure ← status onFailure
    return ⟨← fixedTable table,← casesOf resolve arms,fun ok => if ok then success else failure⟩
  | _ => none

def Switch.select (program : Switch) (op : Nat) : Format :=
  match program.cases.find? (fun (code,_) => code == op) with
  | some (_,arm) => .special arm
  | none => .fixed (program.widths[op]?.getD 0)

end RegScript.CSource.BaseScan
