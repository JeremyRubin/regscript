import RegScript.CSource.Header.Base
import RegScript.CSource.Clang.Verifier

namespace RegScript.CSource.BaseScan
open RestrictedC.Verifier (Expr Program)

def byteRead (name : String) : Expr → Bool
  | .convert .integral "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var dest "uint8_t")]) => dest == name
  | _ => false

/-- Both scanners discard the payload. Check the null output pointer
and recover the original length expression before promotion. -/
def skipLength : Expr → Option Expr
  | .convert .integral "int" (.call "_Bool" (.convert .function "_Bool (*)(Reader *, size_t, RsSpan *)"
      (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
      [.load (.param "r" "Reader *"),.convert .integral "size_t" n,.convert .nullPtr "RsSpan *" .null]) =>
    some n
  | _ => none

private def operation (e : Expr) : Option VectorOp := do
  if byteRead "count" e then return .readCount
  match ← skipLength e with
  | .load (.var "count" "uint8_t") => return .skipCount
  | .load (.param "prefix" "unsigned int") => return .skipPrefix
  | _ => none

def decodeVector : Program → Option (List VectorOp)
  | ⟨"skip_vector","_Bool","static ",[⟨"r","Reader *",none,none,false⟩,⟨"prefix","unsigned int",none,none,false⟩],
      .block [.declare [⟨"count","uint8_t",none,none,false⟩],
        .ret (.convert .truth "_Bool" (.op "&&" "int" (.op "&&" "int" a b) c))]⟩ =>
    [a,b,c].mapM operation
  | _ => none

end RegScript.CSource.BaseScan
