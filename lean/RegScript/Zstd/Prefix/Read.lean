import RegScript.Zstd.Prefix.Tape

namespace RegScript.Zstd.Prefix
open WordEncoding (Byte)
open RestrictedC (prefixProgram)
open Native (maximum readPrefix prefixLength finishPrefix)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def start (tag : Byte) (tail : List Byte) : State :=
  {input := some tail, tag := some (some [tag])}

private theorem first (tag : Byte) (tail : List Byte) :
    suffix 1 {input := some (tag :: tail)} = suffix 2 (start tag tail) := by
  rfl

private def extension (s : State) : Reply :=
  match imported.program.body with
  | .block (_ :: _ :: _ :: _ :: .branch _ y _ :: _) => execute s (suffix 5) y
  | _ => none

private theorem single (tag : Byte) (tail : List Byte) (small : tag.toNat < 253) :
    suffix 2 (start tag tail) = some ((finishPrefix tag.toNat tail).map report) := by
  let s := start tag tail
  let forbidden := do
    let x ← checked 31 tag.toNat
    return (decide (x = 255)).toNat
  have int : tag.toNat < 2^31 := by omega
  have uint : tag.toNat < 2^32 := by omega
  change (if tag.toNat = 0 then some none else
    forbidden.bind (fun n => if n = 0 then
      (checked 32 tag.toNat).bind fun size =>
        (checked 31 tag.toNat).bind fun x =>
          if x ≥ 253 then extension {s with size := some size}
          else suffix 5 {s with size := some size}
    else some none)) = _
  by_cases pos : tag.toNat = 0
  · simp [pos,finishPrefix,guard]
    rfl
  simp [pos,forbidden,checked,int,uint,show tag.toNat ≠ 255 by omega,Nat.not_le.mpr small]
  exact finish s _ _ pos (by unfold maximum; omega)

private def parse (body : List Byte) : Reply :=
  some (((prefixLength body).bind fun (n,t) => finishPrefix n t).map report)

private theorem extended (s : State) (size minimum : Nat) (tail : List Byte)
    (positive : 0 < minimum) {load : Option Nat} (loaded : load = some size) :
    (load.bind fun n => if n < minimum then some none else if n > maximum then some none else
      suffix 5 {s with size := some n, input := some tail}) =
      some ((Option.bind (do guard (minimum ≤ size); return (size,tail))
        fun (n,t) => finishPrefix n t).map report) := by
  rw [loaded,Option.bind_some]
  by_cases fits : minimum ≤ size
  · by_cases cap : size ≤ maximum
    · rw [if_neg (Nat.not_lt.mpr fits), if_neg (Nat.not_lt.mpr cap)]
      simp [guard,fits]
      exact finish s _ _ (by omega) cap
    · simp [guard,fits,Nat.not_lt.mpr fits,Nat.lt_of_not_ge cap,finishPrefix,cap]
      rfl
  · simp [guard,fits,Nat.lt_of_not_ge fits]
    rfl

private theorem marker (tail : List Byte) :
    suffix 2 (start 253 tail) = parse (253 :: tail) := by
  match tail with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    exact extended {start 253 rest with p := some (some [a,b])}
      _ 253 rest (by decide) (Little.le16 a b [])

private theorem wide (tail : List Byte) :
    suffix 2 (start 254 tail) = parse (254 :: tail) := by
  match tail with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | [_,_,_] => rfl
  | a :: b :: c :: d :: rest =>
    exact extended {start 254 rest with p := some (some [a,b,c,d])}
      _ 65536 rest (by decide) (Little.le32 a b c d [])

private theorem entry (body : List Byte) :
    run (some body) imported.program =
      if body.length ≥ maximum then some none else suffix 1 {input := some body} := by
  rfl

private theorem length_eq (body : List Byte) :
    suffix 1 {input := some body} = parse body := by
  cases body with
  | nil => rfl
  | cons tag tail =>
    rw [first]
    by_cases small : tag.toNat < 253
    · rw [single tag tail small]
      simp [parse,prefixLength,prefixProgram,guard,small,show tag.toNat ≠ 255 by omega]
    have bound := tag.isLt
    have : tag = 253 ∨ tag = 254 ∨ tag = 255 := by
      simp only [← BitVec.toNat_inj]
      change tag.toNat = 253 ∨ tag.toNat = 254 ∨ tag.toNat = 255
      omega
    rcases this with rfl | rfl | rfl
    · exact marker _
    · exact wide _
    · rfl

/-- A defined zero return on every rejected input. On success both
the remaining cursor and the exact tape pointer agree with readPrefix. -/
theorem run_eq (input : Pointer) :
    run input imported.program = some ((input.bind readPrefix).map report) := by
  cases input with
  | none => rfl
  | some body =>
    rw [entry,length_eq]
    by_cases fits : body.length < maximum
    · simp [Nat.not_le.mpr fits,parse,readPrefix,guard,fits]
    · simp [Nat.le_of_not_gt fits,readPrefix,guard,fits]
      rfl

end RegScript.Zstd.Prefix
