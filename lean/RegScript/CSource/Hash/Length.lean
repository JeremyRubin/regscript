import RegScript.CSource.Memory.Counted
import RegScript.CSource.Dispatch.Switch
import RegScript.CSource.Hash.Parser
import RegScript.CSource.Hash.Vector

namespace RegScript.CSource.SpanLength
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384

private def size : Expr → Option UInt64
  | .convert .integral "size_t" (.num n "int") => do
    guard (n < 2^31)
    return n.toUInt64
  | _ => none

private def test (count : Nat) : Expr → UInt64 → UInt64 → Option UInt64
  | .op "<" "int" (.load (.var "i" "size_t")) (.load (.param "count" "size_t")) =>
    Counted.test count
  | _ => fun _ _ => none

private def inc : Expr → UInt64 → Option UInt64
  | .unary "++" "size_t" (.var "i" "size_t") => Counted.inc
  | _ => fun _ => none

private def add (parts : List Bytes) (i n : UInt64) : Option UInt64 := do
  let part ← parts[i.toNat]?
  return n + part.length.toUInt64

private def step (parts : List Bytes) : Stmt → UInt64 → UInt64 → Option UInt64
  | .eval (.update "+=" "size_t" "size_t" (.var "n" "size_t")
      (.convert .unqual "size_t" (.dot "len" "const size_t" (.index "const RsSpan"
        (.load (.param "parts" "const RsSpan *")) (.load (.var "i" "size_t")))))) =>
    add parts
  | _ => fun _ _ => none

/-- The array contains exactly the initialized prefix of the segment
table. An attempted read beyond that prefix gets stuck. -/
def run (parts : List Bytes) (p : Program) : Option UInt64 := do
  let [⟨"parts","const RsSpan *",none,none,false⟩,⟨"count","size_t",none,none,false⟩] :=
    p.params | none
  let .block [.declare [⟨"n","size_t",some init,none,false⟩],
      .forLoop (.declare [⟨"i","size_t",some start,none,false⟩]) cond advance body,
      .ret (.load (.var "n" "size_t"))] := p.body | none
  let n ← size init
  let i ← size start
  Counted.loop (test parts.length cond) (step parts body) (inc advance) i n parts.length

theorem program : Clang.read Hash.importedTotalLength = Dispatch.lookup "total_length" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 0) (by decide))

private def plus (n : UInt64) (part : Bytes) := n + part.length.toUInt64

/-- The bound on the complete sum suffices for every individual
conversion and addition, including before the preimage size check. -/
private theorem exact_sum (parts : List Bytes) (n : UInt64)
    (fits : n.toNat + parts.flatten.length < 2^64) :
    (parts.foldl plus n).toNat = n.toNat + parts.flatten.length := by
  induction parts generalizing n with
  | nil => simp
  | cons part parts ih =>
    simp only [List.flatten_cons,List.length_append] at fits ⊢
    have len : part.length.toUInt64.toNat = part.length :=
      Nat.mod_eq_of_lt (by omega)
    have next : (plus n part).toNat = n.toNat + part.length := by
      rw [plus,UInt64.toNat_add,len,Nat.mod_eq_of_lt (by omega)]
    rw [List.foldl_cons,ih _ (by omega),next,Nat.add_assoc]

theorem total_length (parts : List Bytes) (count : parts.length < 2^64)
    (fits : parts.flatten.length < 2^64) :
    ((Clang.read Hash.importedTotalLength).bind (run parts)).map UInt64.toNat =
      some parts.flatten.length := by
  rw [program]
  change (Counted.loop (Counted.test parts.length) (add parts) Counted.inc 0 0 parts.length).map _ = _
  have loaded (j v : UInt64) (h : j.toNat < parts.length) :
      add parts j v = some (plus v parts[j.toNat]) := by
    rw [add,List.getElem?_eq_getElem h]
    rfl
  rw [Counted.fold parts count _ _ loaded,Option.map_some,exact_sum _ _ (by simpa only [UInt64.toNat_zero,Nat.zero_add])]
  simp

def measure (parts : List Bytes) : Option Nat :=
  ((Dispatch.lookup "total_length").bind (run parts)).map UInt64.toNat

theorem measure_eq (parts : List Bytes) (count : parts.length ≤ 64)
    (short : ∀ x ∈ parts, x.length ≤ 520) :
    measure parts = some (HashVector.totalLength parts) := by
  have sum := ValueOperand.sum_safe parts [] (by simpa) (by simpa)
  rw [ValueOperand.fold_length] at sum
  rw [measure,← program,HashVector.total_eq,total_length parts (by omega) (by omega)]

end RegScript.CSource.SpanLength
