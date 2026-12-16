import RegScript.ReleaseSiteEffects
import RegScript.ReleasePartitions

namespace RegScript.ReleaseSite
open ReleaseControl

private theorem bank_no_ordinary (dst kind : Nat) (bs : Bytes) (h : UInt8) (args rest : Bytes) :
    bankFrame dst kind bs ≠ some (.special (.ordinary h args) rest) := by
  by_cases valid : dst < 15
  · by_cases ext : kind ≥ 0xa0
    all_goals by_cases age : kind/16 = 4 || (kind = 0xa0 || kind = 166)
    all_goals cases bs with
    | nil => simp [bankFrame,guard,valid,ext,age]
    | cons a xs => cases xs <;> simp [bankFrame,guard,valid,ext,age] <;>
      split <;> simp [Option.bind_eq_some_iff]
  · simp [bankFrame,guard,valid,failure]

private theorem special_def {d : Directory} {loops h tail a rest}
    (read : frame d true loops h tail = some (.special a rest)) {p q os pc} : Agrees p q os pc a := by
  cases a with
  | ordinary k args =>
    exfalso
    unfold frame at read
    split at read
    · simp [bind,Option.bind_eq_some_iff] at read
    · cases tail with
      | nil => cases read
      | cons t ts =>
        dsimp only at read
        split at read
        · split at read <;> cases read
        split at read
        · simp [guard,failure,bind] at read
        split at read
        · simp [guard,failure,bind] at read
        split at read
        · exact bank_no_ordinary _ _ _ _ _ _ read
        split at read <;> simp [bind,Option.bind_eq_some_iff] at read
  | _ => trivial

private theorem ordinary_def {d : Directory} {loops h tail args rest}
    (read : frame d true loops h tail = some (.ordinary (.op args rest))) : ¬ asks h args := by
  intro yes
  obtain ⟨fam,selector⟩ := yes
  have part : tail = args++rest := frame_parts _ _ _ _ _ _ read
  cases args with
  | nil => cases selector
  | cons kind xs =>
    cases selector
    subst tail
    simp [frame,fam] at read

/-- A preflight-admitted routine cannot query a signature site. The proof
also covers the declared bank arms and physically framed policy operands. -/
theorem definitionSites (d : Directory) (fuel pc : Nat) (depth : Depth) (bytes : Bytes)
    (rev code : List Instr) (parsed : scanRange d true fuel pc depth bytes rev = .code code)
    (p q : List Nat → Nat → Option Nat) (os : List Nat) (prior : Sites (Agrees p q) os rev.reverse) :
    Sites (Agrees p q) os code := by
  induction fuel generalizing pc depth bytes rev code os with
  | zero => cases bytes <;> cases parsed; exact prior
  | succ fuel ih =>
    cases bytes with
    | nil => cases parsed; exact prior
    | cons h tail =>
      simp only [scanRange] at parsed
      cases rd : frame d true depth.loops h tail with
      | none => rw [rd] at parsed; cases parsed
      | some f =>
        rw [rd] at parsed
        cases f with
        | special a rest =>
          apply ih _ _ _ _ _ parsed os
          simpa only [List.reverse_cons] using prior.append (.atom (special_def rd) (.nil os))
        | ordinary f =>
          cases f with
          | success => cases parsed
          | op args rest =>
            apply ih _ _ _ _ _ parsed os
            have ok : Agrees p q os pc (.ordinary h args) := fun yes => (ordinary_def rd yes).elim
            simpa only [List.reverse_cons] using prior.append (.atom ok (.nil os))
          | loop count body rest =>
            dsimp only at parsed
            split at parsed <;> try contradiction
            cases sub : scanRange d true fuel (pc+3) {depth with loops := depth.loops+1} body [] with
            | invalid | success => rw [sub] at parsed; cases parsed
            | code inner =>
              rw [sub] at parsed
              apply ih _ _ _ _ _ parsed os
              simpa only [List.reverse_cons] using prior.append
                (Sites.loop (n := count) body.length (fun o _ => ih _ _ _ _ _ sub (o::os) (.nil _)) (.nil _))
          | branch cond n yes no rest =>
            dsimp only at parsed
            split at parsed <;> try contradiction
            let deeper := {depth with branches := depth.branches+1}
            cases hy : scanRange d true fuel (pc+n) deeper yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1}=deeper from rfl,hy] at parsed; cases parsed
            | code yc =>
              rw [show {depth with branches := depth.branches+1}=deeper from rfl,hy] at parsed
              cases hn : scanRange d true fuel (pc+n+yes.length) deeper no [] with
              | invalid | success => rw [hn] at parsed; cases parsed
              | code nc =>
                rw [hn] at parsed
                apply ih _ _ _ _ _ parsed os
                simpa only [List.reverse_cons] using prior.append (.branch cond
                  (ih _ _ _ _ _ hy os (.nil _)) (ih _ _ _ _ _ hn os (.nil _)) (.nil _))

end RegScript.ReleaseSite
