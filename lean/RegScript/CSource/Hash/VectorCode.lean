import RegScript.CSource.Dispatch.Switch
import RegScript.CSource.Hash.Parser
import RegScript.Verifier.Source.Hash

namespace RegScript.CSource.VectorCode
open RestrictedC.Verifier Clang

/-- In a guard of the form if (a || b) return false, success requires
both subexpressions to be false, with a evaluated first. -/
inductive Instruction where
  | hashFields
  | segmentList
  | readWidth
  | rejectWidth (n : Nat)
  | limitWidth (n : Nat)
  | segments
  | total
  | limitLength (n : Nat)
  | debit
  | digest
  | increment
  | tally
  | write

private def machine : Expr → Bool
  | .load (.param "m" "Machine *") => true
  | _ => false

private def reader : Expr → Bool
  | .load (.param "r" "Reader *") => true
  | _ => false

private def array : Expr → Bool
  | .convert .array "RsSpan *" (.var "parts" "RsSpan[64]") => true
  | _ => false

private def inputs : Expr → Bool
  | .convert .noop "const RsSpan *" parts => array parts
  | _ => false

private def count : Expr → Bool
  | .load (.var "count" "size_t") => true
  | _ => false

private def length : Expr → Bool
  | .load (.var "length" "size_t") => true
  | _ => false

private def output : Expr → Bool
  | .convert .array "uint8_t *" (.var "out" "uint8_t[32]") => true
  | _ => false

private def failed : Expr → Option Instruction
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *, uint8_t *)"
      (.fn "rs_hash_fields" "_Bool (Reader *, uint8_t *, uint8_t *)"))
      [r,.unary "&" "uint8_t *" (.var "width" "uint8_t"),
       .unary "&" "uint8_t *" (.var "selectors" "uint8_t")] => do
    guard (reader r)
    return .hashFields
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *, size_t *, unsigned int)"
      (.fn "rs_segment_list" "_Bool (Machine *, Reader *, RsSpan *, size_t *, unsigned int)"))
      [m,r,p,.unary "&" "size_t *" (.var "count" "size_t"),
       .convert .integral "unsigned int" (.load (.var "selectors" "uint8_t"))] => do
    guard (machine m && reader r && array p)
    return .segmentList
  | .call "_Bool" (.convert .function "_Bool (*)(Reader *, uint8_t *)"
      (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [r,.unary "&" "uint8_t *" (.var "width" "uint8_t")] => do
    guard (reader r)
    return .readWidth
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *, size_t *)"
      (.fn "rs_segments" "_Bool (Machine *, Reader *, RsSpan *, size_t *)"))
      [m,r,p,.unary "&" "size_t *" (.var "count" "size_t")] => do
    guard (machine m && reader r && array p)
    return .segments
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, size_t)"
      (.fn "debit" "_Bool (Machine *, size_t)"))
      [m,.call "size_t" (.convert .function "size_t (*)(size_t, size_t)"
        (.fn "vector_work" "size_t (size_t, size_t)")) [n,c]] => do
    guard (machine m && length n && count c)
    return .debit
  | .call "_Bool" (.convert .function "_Bool (*)(Machine *, RsHash, const RsSpan *, size_t, uint8_t *)"
      (.fn "digest" "_Bool (Machine *, RsHash, const RsSpan *, size_t, uint8_t *)"))
      [m,.convert .integral "RsHash" (.enumVal "RS_SHA256"),p,c,out] => do
    guard (machine m && inputs p && count c && output out)
    return .digest
  | _ => none

private def tests : Expr → Option (List Instruction)
  | .op "||" "int" left right => do return (← tests left) ++ (← tests right)
  | .unary "!" "int" call => do return [← failed call]
  | .op op "int" (.convert .integral "int" (.load (.var "width" "uint8_t"))) (.num n "int") =>
    match op with
    | "==" => some [.rejectWidth n]
    | ">" => some [.limitWidth n]
    | _ => none
  | .op ">" "int" n (.convert .integral "size_t" (.num max "int")) => do
    guard (length n)
    return [.limitLength max]
  | _ => none

private def statement : Stmt → Option (List Instruction)
  | .branch cond (.ret (.convert .truth "_Bool" (.num 0 "int"))) .absent => tests cond
  | .declare [⟨"length","size_t",some (.call "size_t"
      (.convert .function "size_t (*)(const RsSpan *, size_t)"
        (.fn "total_length" "size_t (const RsSpan *, size_t)")) [p,c]),none,false⟩] => do
    guard (inputs p && count c)
    return [.total]
  | .eval (.unary "++" "uint32_t" (.dot "hash_calls" "uint32_t" (.arrow "result" "RsResult" m))) => do
    guard (machine m)
    return [.increment]
  | .eval (.update "+=" "uint32_t" "uint32_t" (.dot "hash_blocks" "uint32_t" (.arrow "result" "RsResult" m))
      (.cast .integral "uint32_t" (.call "size_t"
        (.convert .function "size_t (*)(size_t)" (.fn "blocks" "size_t (size_t)")) [n]))) => do
    guard (machine m && length n)
    return [.tally]
  | _ => none

private def writes : Stmt → Bool
  | .ret (.call "_Bool" (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan)"
      (.fn "rs_write_value" "_Bool (Machine *, unsigned int, RsSpan)"))
      [m,.load (.param "dst" "unsigned int"),
       .load (.literal "RsSpan" (.init "RsSpan" [
         .convert .noop "const uint8_t *" out,
         .convert .integral "size_t" (.load (.var "width" "uint8_t"))]))]) =>
    machine m && output out
  | _ => false

def read (packed : Bool) (p : Program) : Option (List Instruction) := do
  let [⟨"m","Machine *",none,none,false⟩,⟨"r","Reader *",none,none,false⟩,
       ⟨"dst","unsigned int",none,none,false⟩] := p.params | none
  let .block (.declare [⟨"width","uint8_t",none,none,false⟩,⟨"out","uint8_t[32]",none,none,false⟩] ::
      .declare [⟨"parts","RsSpan[64]",none,none,false⟩] ::
      .declare [⟨"count","size_t",none,none,false⟩] ::
      .branch (.load (.arrow "deques" "Deques *" m))
        (.block [.declare [⟨"selectors","uint8_t",none,none,false⟩],packedCheck])
        flatCheck :: tail) := p.body | none
  guard (machine m)
  let body := (if packed then packedCheck else flatCheck) :: tail
  let last :: rest := body.reverse | none
  guard (writes last)
  return (← rest.reverse.mapM statement).flatten ++ [.write]

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem program : Clang.read Hash.importedHashVector = Dispatch.lookup "hash_vector" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 2) (by decide))

theorem imported :
    (Clang.read Hash.importedHashVector).bind (read false) =
      some [.readWidth,.rejectWidth 0,.limitWidth 32,.segments,.total,
        .limitLength 1024,.debit,.digest,.increment,.tally,.write] := by
  rw [program]
  rfl

theorem packed_imported :
    (Clang.read Hash.importedHashVector).bind (read true) =
      some [.hashFields,.segmentList,.total,.limitLength 1024,
        .debit,.digest,.increment,.tally,.write] := by
  rw [program]
  rfl

end RegScript.CSource.VectorCode
