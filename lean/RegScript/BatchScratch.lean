import RegScript.CSourceReleaseExecHeader

namespace RegScript.CSource.BatchScratch
open ReleaseControl

def atom : Atom → Nat
  | .batch b => b.banks.length
  | _ => 0

mutual
  def instruction : Instr → Nat
    | .atom _ a => atom a
    | .loop _ _ xs => peak xs
    | .branch _ xs ys => max (peak xs) (peak ys)
  def peak : List Instr → Nat
    | [] => 0
    | i::rest => max (instruction i) (peak rest)
end

private theorem append (a b : List Instr) : peak (a++b) = max (peak a) (peak b) := by
  induction a with
  | nil => simp [peak]
  | cons i xs ih => simp [peak,ih,Nat.max_assoc]

private theorem reverse (xs : List Instr) : peak xs.reverse = peak xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [List.reverse_cons,append,ih,peak,Nat.max_comm]

private theorem batch_fits {d : Directory} {defn : Bool} {loops : Nat}
    {h : UInt8} {tail rest : Bytes} {a : Atom}
    (got : frame d defn loops h tail = some (.special a rest)) :
    4 * atom a ≤ 520000 - d.bankBytes := by
  cases a with
  | ordinary | bank | call => simp [atom]
  | batch b =>
    have r := ReleaseExecHeader.batch_wire _ _ _ _ _ _ _ got
    simp only [ReleaseBatch.read,bind,Option.bind_eq_some_iff] at r
    obtain ⟨⟨raw,tail'⟩,_,b',hb,eq⟩ := r
    cases eq
    simp only [ReleaseBatch.Raw.decode,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hb
    obtain ⟨_,room,_,_,_,_,_,_,eq⟩ := hb
    subst b
    by_cases fits : 4 * raw.banks.length ≤ 520000 - d.bankBytes
    · exact fits
    · simp [guard, failure, fits] at room

/-- A structural scan visits each arm and each loop body once. A BATCH
updates the workspace high-water mark even in a skipped execution arm. -/
theorem scan_bound (d : Directory) (defn : Bool) (fuel off : Nat) (depth : Depth)
    (wire : Bytes) (rev code : List Instr)
    (ok : scanRange d defn fuel off depth wire rev = .code code)
    (before : 4 * peak rev ≤ 520000-d.bankBytes) : 4 * peak code ≤ 520000-d.bankBytes := by
  induction fuel generalizing off depth wire rev code with
  | zero =>
    cases wire with
    | nil => cases ok; simpa [reverse] using before
    | cons => cases ok
  | succ fuel ih =>
    cases wire with
    | nil => cases ok; simpa [reverse] using before
    | cons h tail =>
      simp only [scanRange] at ok
      cases read : frame d defn depth.loops h tail with
      | none => rw [read] at ok; cases ok
      | some f =>
        rw [read] at ok
        cases f with
        | special a rest =>
          apply ih _ _ _ _ _ ok
          have fits := batch_fits read
          simp [peak,instruction]; omega
        | ordinary f => cases f with
          | success => cases defn <;> cases ok
          | op args rest =>
            apply ih _ _ _ _ _ ok
            simpa [peak,instruction,atom] using before
          | loop last bytes rest =>
            dsimp only at ok
            split at ok <;> try contradiction
            let inner := {depth with loops := depth.loops+1}
            cases sub : scanRange d defn fuel (off+3) inner bytes [] with
            | invalid | success => rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at ok; cases ok
            | code xs =>
              rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at ok
              apply ih _ _ _ _ _ ok
              have fits := ih _ _ _ _ _ sub (by simp [peak])
              simp [peak,instruction]; omega
          | branch cond n yes no rest =>
            dsimp only at ok
            split at ok <;> try contradiction
            let inner := {depth with branches := depth.branches+1}
            cases left : scanRange d defn fuel (off+n) inner yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at ok; cases ok
            | code xs =>
              rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at ok
              cases right : scanRange d defn fuel (off+n+yes.length) inner no [] with
              | invalid | success => rw [right] at ok; cases ok
              | code ys =>
                rw [right] at ok
                apply ih _ _ _ _ _ ok
                have l := ih _ _ _ _ _ left (by simp [peak])
                have r := ih _ _ _ _ _ right (by simp [peak])
                simp [peak,instruction]; omega

end RegScript.CSource.BatchScratch
