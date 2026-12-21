import RegScript.Zstd.Header.Mass

namespace RegScript.Zstd.Header.Fse
open RestrictedC (readProgram buildProgram)

/-- A false return leaves no table. On a true return the reader has
already published the cursor and the caller observes the built table. -/
private def complete (initial : Array Nat) : Reply → Option (Option (Table × ByteArray))
  | some (_,none) => some none
  | some (some log,some (freq,tail)) => do
    return some (← BuildFse.invoke log freq initial,tail)
  | _ => none

def invoke (input : ByteArray) (maxLog alphabet : Nat) (initial : Array Nat) :
    Option (Option (Table × ByteArray)) := do
  let (false,p) ← CSource.Clang.readDeclaration (readProgram.tree buildProgram.capacity) | none
  complete initial (run input maxLog alphabet p)

private def build (input : ByteArray) (log : Nat) (decoded : Option (List Int × Nat)) :
    Option (Table × ByteArray) := do
  let (freq,stop) ← decoded
  return (← nativeBuildFse log freq,input.extract stop input.size)

private theorem inactive {freq : List Int} (log : Nat)
    (few : (freq.filter (· != 0)).length < 2) :
    nativeBuildFse log freq = none := by
  cases h : nativeBuildFse log freq with
  | none => rfl
  | some t =>
    rw [nativeBuildFse_eq] at h
    simp only [buildFse,buildWith,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,active,_⟩ := h
    simp [guard] at active
    omega

private theorem complete_eq (input : ByteArray) (log alphabet : Nat) (initial : Array Nat)
    (lo : 5 ≤ log) (hi : log ≤ 9) (cap : alphabet ≤ 53) (room : 2^log ≤ initial.size) :
    let decoded := distribution bitRead input alphabet 4 (2^log) #[] (alphabet+1)
    complete initial (report input log decoded) = some (build input log decoded) := by
  dsimp only
  cases ok : distribution bitRead input alphabet 4 (2^log) #[] (alphabet+1) with
  | none => rfl
  | some result =>
    obtain ⟨freq,stop⟩ := result
    rw [report]
    by_cases few : (freq.filter (· != 0)).length < 2
    · rw [if_pos few]
      simp [build,inactive log few,complete,reject]
    · have valid := builder_valid cap lo hi (Nat.le_of_not_gt few) ok
      obtain ⟨t,actual,spec⟩ := BuildFse.build_fse valid initial room
      simp [few,complete,actual,build,spec]

private theorem native (input : ByteArray) (maxLog alphabet : Nat) :
    nativeReadFse input maxLog alphabet =
      if 4 ≤ input.size*8 then
        let log := bitRead input 0 4 + 5
        if log > maxLog then none else
          build input log (distribution bitRead input alphabet 4 (2^log) #[] (alphabet+1))
      else none := by
  rw [nativeReadFse_eq,wordRead_eq,readFse,readFseWith]
  by_cases present : 4 ≤ input.size*8
  · by_cases limit : bitRead input 0 4 + 5 ≤ maxLog
    · simp [present,limit,forward,guard,Nat.not_lt.mpr limit,build,
        nativeBuildFse_eq,ZstdFse.size]
    · simp [present,limit,forward,guard,Nat.lt_of_not_ge limit]
  · have missing : forward bitRead input 0 4 = none := by simp [forward,guard,present]
    rw [missing,if_neg present]
    rfl

/-- For every supported log and alphabet, both outcomes execute.
The initial table contents are arbitrary. The caller need only
allocate enough entries for the largest permitted log. -/
theorem read_fse (input : ByteArray) (maxLog alphabet : Nat) (initial : Array Nat)
    (limit : maxLog ≤ 9) (cap : alphabet ≤ 53) (room : 2^maxLog ≤ initial.size) :
    invoke input maxLog alphabet initial = some (nativeReadFse input maxLog alphabet) := by
  rw [invoke,parsed]
  change complete initial (run input maxLog alphabet imported.program) = _
  rw [run_eq input maxLog alphabet limit cap,native]
  split
  · dsimp only
    split
    · rfl
    · rename_i accepted
      exact complete_eq input _ alphabet initial (by omega) (by omega) cap
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt accepted)) room)
  · rfl

open Lean in
run_cmd do
  for name in [``parsed,``run_eq,``builder_valid,``read_fse] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in FSE reader proof {name}"

end RegScript.Zstd.Header.Fse
