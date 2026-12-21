import RegScript.CSource.Walk.Parser

namespace RegScript.CSource.LiteralIR
open RestrictedC (literalProgram LiteralTest)
open RestrictedC.Verifier (Expr Program)

/-- The comparison is in uint64_t. Target headers can leave the
subtraction uncast when size_t already has the same type. -/
private def remaining (r : Reader) : Expr → Option Nat
  | .convert .integral "uint64_t" x => remaining r x
  | .op "-" "size_t"
      (.load (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))))
      (.load (.arrow "pos" "size_t" (.load (.param "r" "Reader *")))) => some (r.len - r.pos)
  | _ => none

private def size (max n : Nat) : Expr → Option Nat
  | .cast .integral "size_t" (.load (.param "len" "uint64_t")) => some (n % (max+1))
  | .cast .noop "size_t" (.load (.param "len" "uint64_t")) => some n
  | _ => none

/-- Thread the reader through the left operand of &&. On false the
right operand, including its size_t cast and rs_take, never runs. -/
def test (max n : Nat) : Expr → Reader → Option (Bool × Reader)
  | .op "&&" "int" lhs rhs,r => do
    let (pass,next) ← test max n lhs r
    if pass then test max n rhs next else return (false,next)
  | .op "<=" "int" (.load (.param "len" "uint64_t")) rhs,r =>
    return (decide (n ≤ (← remaining r rhs)),r)
  | .convert .integral "int" (.call "_Bool" (.convert .function
      "_Bool (*)(Reader *, size_t, RsSpan *)" (.fn "rs_take" "_Bool (Reader *, size_t, RsSpan *)"))
      [.load (.param "r" "Reader *"),width,.convert .nullPtr "RsSpan *" .null]),r => do
    let (ok,next,_) := Reader.take (← size max n width) r none
    return (ok,next)
  | _,_ => none

def run (max n : Nat) (r : Reader) : Program → Option (Bool × Reader)
  | ⟨"skip_literal","_Bool","static ",[⟨"r","Reader *",none,none,false⟩,
      ⟨"len","uint64_t",none,none,false⟩],.block [.ret (.convert .truth "_Bool" expr)]⟩ =>
    test max n expr r
  | _ => none

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private def take (n : Nat) (r : Reader) :=
  let (ok,next,_) := Reader.take n r none
  some (ok,next)

theorem generated (abi : Bool) (max n : Nat) (r : Reader) :
    (Clang.read (literalProgram.tree abi)).bind (run max n r) =
      if decide (n ≤ r.len - r.pos) then take (if abi then n else n % (max+1)) r
      else some (false,r) := by
  cases abi <;> rfl

theorem read_iff (t : Tree) : LiteralRead.read t = some literalProgram ↔
    ∃ abi, Clang.read t = Clang.read (literalProgram.tree abi) := by
  rw [LiteralRead.read_iff]
  constructor
  · rintro ⟨abi,rfl⟩
    exact ⟨abi,rfl⟩
  · rintro ⟨abi,eq⟩
    have found : (Clang.read (literalProgram.tree abi)).isSome = true := by cases abi <;> rfl
    obtain ⟨_,parsed⟩ := Option.isSome_iff_exists.mp found
    rw [parsed] at eq
    exact ⟨abi,(Clang.sound eq).trans (Clang.sound parsed).symm⟩

def execute (max n : Nat) (r : Reader) :=
  run max n r Clang.Helpers.reader[0].program

theorem effect (max n : Nat) (r : Reader) (bound : r.len ≤ max) :
    execute max n r = some (if n ≤ r.len - r.pos then (true,r.skip n) else (false,r)) := by
  have source : Clang.read PolicyRead.importedLiteral = some Clang.Helpers.reader[0].program :=
    Clang.Helpers.reader_read _ (List.getElem_mem (l := Clang.Helpers.reader) (n := 0) (by decide))
  obtain ⟨abi,same⟩ := (read_iff _).mp PolicyRead.skip_literal_source
  have eval := generated abi max n r
  rw [← same,source,Option.bind_some] at eval
  rw [execute,eval]
  by_cases fit : n ≤ r.len - r.pos
  · have small := Nat.mod_eq_of_lt (show n < max+1 by omega)
    simp [fit,small,take,Reader.take_eq]
  · simp [fit]

def skip (max n : Nat) (r : Reader) : Option (Option Reader) :=
  (execute max n r).map fun (ok,next) => if ok then some next else none

theorem skip_eq (max n : Nat) (r : Reader) (bound : r.len ≤ max) :
    skip max n r = some (PolicyRead.literalCode.eval n Reader.take? r) := by
  rw [skip,effect max n r bound,PolicyRead.literal_code]
  by_cases fit : n ≤ r.len - r.pos <;>
    simp [fit,literalProgram,LiteralTest.eval,Reader.take?,Reader.take_eq]

end RegScript.CSource.LiteralIR
