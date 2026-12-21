import RegScript.Zstd.Prefix.Run

namespace RegScript.Zstd.Prefix
open WordEncoding (Byte)
open RestrictedC (prefixProgram PrefixProgram pageCount)
open Native (slots page maximum finishPrefix)

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def report (h : Prefix) : Parsed :=
  ⟨h.size,if slots * page < h.size then some h.tape else none,h.payload⟩

/-- Resume at the nth statement of the recovered compound statement. -/
def suffix (n : Nat) (s : State) : Reply :=
  match imported.program.body with
  | .block xs => sequence s (fun _ => none) (xs.drop n)
  | _ => none

private theorem resident (s : State) (size : Nat) (tail : List Byte) (pos : size ≠ 0)
    (small : size ≤ slots * page) :
    suffix 5 {s with size := some size, input := some tail} =
      some ((finishPrefix size tail).map report) := by
  change (if size > slots * page then _ else
    if tail.length = 0 then some none else if tail.length > size then some none else
    if size = 0 then some none else some (some (Parsed.mk size none tail))) = _
  have cap : size ≤ maximum := by unfold slots page at small; unfold maximum; omega
  simp [finishPrefix,PrefixProgram.tapeBits,pos,cap,Nat.not_lt.mpr small,
    PrefixProgram.tapeBytes,prefixProgram,guard,small]
  by_cases empty : tail = []
  · simp [empty]
    rfl
  by_cases fits : tail.length ≤ size
  · simp [empty,fits,report,Nat.not_lt.mpr fits,Nat.not_lt.mpr small]
  · simp [empty,fits,Nat.lt_of_not_ge fits]
    rfl

/-- Resume inside the schedule branch with the original return path. -/
private def paged (n : Nat) (s : State) : Reply :=
  match imported.program.body with
  | .block (_ :: _ :: _ :: _ :: _ :: _ :: .branch _ (.block xs) _ :: _) =>
    sequence s (suffix 7) (xs.drop n)
  | _ => none

private theorem select {b : Prop} [Decidable b] {yes no out : Reply} (ok : b)
    (result : yes = out) : (if b then yes else no) = out := by simp [ok,result]

private theorem paged_start (s : State) (size : Nat) (tail : List Byte)
    (large : slots * page < size) (cap : size ≤ maximum) :
    suffix 5 {s with size := some size, input := some tail} =
      paged 1 {s with
        size := some size, input := some tail, tape := some none,
        bits := some (prefixProgram.tapeBits size slots page)} := by
  let extra := do
    let pages ← (do
      let n ← (do
        let sum ← checked 32 (size + page)
        guard (1 ≤ sum)
        return sum - 1)
      guard (page ≠ 0)
      return n / page)
    guard (slots ≤ pages)
    return pages - slots
  have ⟨fits,positive,enough,_,bits,_⟩ := Native.tape_bounds large cap
  have one : 1 ≤ size + page := by omega
  have count : extra = some (pageCount size page - slots) := by
    unfold pageCount at enough ⊢
    simp [extra,checked,fits,guard,one,Nat.ne_of_gt positive,enough]
  let bitsOf := do
    checked 32 (6 * (← extra))
  refine select large ?_
  change paged 0 {s with size := some size, input := some tail, tape := some none} = _
  change bitsOf.bind (fun b => paged 1 {s with
    size := some size, input := some tail, tape := some none, bits := some b}) = _
  simp only [PrefixProgram.tapeBits,if_pos large] at bits ⊢
  have bound : 6 * (pageCount size page - slots) < 2^32 := by
    simp only [prefixProgram] at bits
    omega
  simp [bitsOf,count,checked,bound,prefixProgram]

private theorem consume_eq (bytes : List Byte) (n : Nat) :
    consume bytes n = if n > bytes.length then (none,bytes)
      else (some (bytes.take n),bytes.drop n) := by
  by_cases fits : n > bytes.length <;> simp [consume,fits]

private theorem paged_take (s : State) (tail : List Byte) (bits : Nat)
    (fits : bits + 7 < 2^32) :
    paged 1 {s with input := some tail, bits := some bits} =
      let (p,rest) := consume tail ((bits + 7) / 8)
      paged 2 {s with input := some rest, bits := some bits, tape := some p} := by
  let count := do
    let sum ← checked 32 (bits + 7)
    guard ((8 : Nat) ≠ 0)
    return sum / 8
  change count.bind (fun n =>
    let (p,rest) := consume tail n
    paged 2 {s with input := some rest, bits := some bits, tape := some p}) = _
  have : count = some ((bits + 7) / 8) := by simp [count,checked,fits,guard]
  rw [this]
  rfl

private theorem paged_null (s : State) : paged 2 {s with tape := some none} = some none := by
  rfl

private theorem paged_test (s : State) (tape : List Byte) (bits : Nat) :
    let state := {s with tape := some (some tape), bits := some bits}
    paged 2 state = if bits % 8 = 0 then suffix 7 state else (do
      let last ← tape[bits / 8]?
      if last.toNat >>> (bits % 8) = 0 then suffix 7 state else some none) := by
  intro state
  let byte := do
    let n ← (do return (← tape[bits / 8]?).toNat)
    checked 31 n
  let shift := do
    let x ← byte
    guard (bits % 8 < 32)
    return x >>> (bits % 8)
  change (if bits % 8 = 0 then suffix 7 state else
    shift.bind (fun n => if n = 0 then suffix 7 state else some none)) = _
  have small : bits % 8 < 32 := by omega
  have bound (b : Byte) : b.toNat < 2^31 := by have := b.isLt; omega
  simp [shift,byte,guard,small,checked,Option.bind_assoc,bound]

private theorem paged_return (s : State) (size : Nat) (tape payload : List Byte)
    (pos : size ≠ 0) :
    suffix 7 {s with size := some size, input := some payload, tape := some (some tape)} =
      if payload.length = 0 then some none else some (some ⟨size,some tape,payload⟩) := by
  change (if payload.length = 0 then some none else
    if size = 0 then some none else some (some (Parsed.mk size (some tape) payload))) = _
  rw [if_neg pos]

theorem finish (s : State) (size : Nat) (tail : List Byte) (pos : size ≠ 0) (cap : size ≤ maximum) :
    suffix 5 {s with size := some size, input := some tail} =
      some ((finishPrefix size tail).map report) := by
  by_cases large : slots * page < size
  · let bits := prefixProgram.tapeBits size slots page
    have ⟨_,_,_,_,bound,last⟩ := Native.tape_bounds large cap
    change bits + 7 < 2^32 at bound
    let init := {s with tape := some none, size := some size}
    rw [paged_start s size tail large cap,paged_take init tail bits bound,consume_eq]
    let n := (bits + 7) / 8
    by_cases fits : n ≤ tail.length
    · rw [if_neg (Nat.not_lt.mpr fits)]
      dsimp only
      let st := {init with input := some (tail.drop n)}
      rw [paged_test st (tail.take n) bits]
      rw [paged_return {s with bits := some bits} size (tail.take n) (tail.drop n) pos]
      have idx (rem : bits % 8 ≠ 0) : bits / 8 < (tail.take n).length := by
        rw [List.length_take,Nat.min_eq_left fits]
        exact (last rem).1
      have fields : prefixProgram.tapeBits size slots page = bits := rfl
      have count : prefixProgram.tapeBytes bits = n := rfl
      have unit : prefixProgram.byteBits = 8 := rfl
      simp only [finishPrefix,fields,count,unit]
      by_cases full : bits % 8 = 0
      · simp [full,guard,pos,cap,fits,Nat.not_le.mpr large]
        split <;> simp_all [report] <;> rfl
      · have hit := getElem?_pos (tail.take n) (bits / 8) (idx full)
        simp [full,hit,guard,pos,cap,fits,Nat.not_le.mpr large]
        split <;> split <;> simp_all [report] <;> rfl
    · rw [if_pos (Nat.lt_of_not_ge fits)]
      dsimp only
      rw [paged_null {init with bits := some bits, input := some tail}]
      have missing : ¬prefixProgram.tapeBytes bits ≤ tail.length := fits
      unfold bits at missing
      simp [finishPrefix,guard,pos,cap,missing]
      rfl
  · exact resident s size tail pos (Nat.le_of_not_gt large)

end RegScript.Zstd.Prefix
