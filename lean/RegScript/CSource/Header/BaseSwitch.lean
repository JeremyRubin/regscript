import RegScript.CSource.Header.BaseRead
import RegScript.CSource.Header.Outcome

namespace RegScript.CSource.BaseScan
open RestrictedC.Verifier (Expr Stmt Program)

structure Switch where
  widths : List Nat
  cases : List (Nat × Nat)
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

private def vectorPrefix : Expr → Option Nat
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, unsigned int)"
      (.fn "skip_vector" "_Bool (Reader *, unsigned int)"))
      [.load (.param "r" "Reader *"),.convert .integral "unsigned int" (.num n "int")] => do
    guard (n < 2^32)
    return n
  | _ => none

private def casesOf (resolve : String → Option Nat) : List Stmt → Option (List (Nat × Nat))
  | .label (.enumVal label) (.eval (.op "=" "_Bool" (.var "ok" "_Bool") body)) :: .stop :: rest => do
    return (← resolve label,← vectorPrefix body) :: (← casesOf resolve rest)
  | [other,.stop] => do
    fallback other
    return []
  | _ => none

def decode (resolve : String → Option Nat) : Program → Option Switch
  | ⟨"scan_base","Outcome","static ",[⟨"r","Reader *",none,none,false⟩,⟨"op","unsigned int",none,none,false⟩],
      .block [table,.declare [⟨"ok","_Bool",none,none,false⟩],
        .switch (.load (.param "op" "unsigned int")) (.block arms),ret]⟩ => do
    let (.convert .integral "int" (.load (.var "ok" "_Bool")),result) ← HeaderOutcome.decision ret | none
    return ⟨← fixedTable table,← casesOf resolve arms,result⟩
  | _ => none

def Switch.select (program : Switch) (op : Nat) : Format :=
  match program.cases.find? (fun (code,_) => code == op) with
  | some (_,leading) => .vector leading
  | none => .fixed (program.widths[op]?.getD 0)

end RegScript.CSource.BaseScan
