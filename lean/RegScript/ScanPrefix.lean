import RegScript.Wire

namespace RegScript.Wire

/-- A caller's decoded instructions prefix any completed program. -/
def ScanResult.prepend (before : List Instr) : ScanResult → ScanResult
  | .malformed => .malformed
  | .success => .success
  | .program code => .program (before ++ code)

private theorem scanRange_append (fuel offset ifDepth loopDepth : Nat)
    (wire : Bytes) (acc rev : List Instr) :
    scanRange fuel offset ifDepth loopDepth wire (acc ++ rev) =
      (scanRange fuel offset ifDepth loopDepth wire acc).prepend rev.reverse := by
  induction fuel generalizing offset ifDepth loopDepth wire acc with
  | zero => cases wire <;> simp [scanRange, ScanResult.prepend]
  | succ fuel ih =>
    cases wire with
    | nil => simp [scanRange, ScanResult.prepend]
    | cons header bytes =>
      simp only [scanRange]
      cases frame header bytes with
      | none => rfl
      | some fr =>
        cases fr with
        | success => rfl
        | op args rest => exact ih _ _ _ _ (.op offset header args :: acc)
        | loop count body rest =>
          by_cases limit : loopDepth ≥ 4
          · simp only [limit, ↓reduceIte]; rfl
          · simp only [limit, ↓reduceIte]
            cases scanRange fuel (offset + 3) ifDepth (loopDepth + 1) body [] with
            | malformed | success => rfl
            | program code => exact ih _ _ _ _ (.loop count body.length code :: acc)
        | branch cond size yes no rest =>
          by_cases limit : ifDepth ≥ 32
          · simp only [limit, ↓reduceIte]; rfl
          · simp only [limit, ↓reduceIte]
            cases scanRange fuel (offset + size) (ifDepth + 1) loopDepth yes [] with
            | malformed | success => rfl
            | program yesCode =>
              cases scanRange fuel (offset + size + yes.length) (ifDepth + 1) loopDepth no [] with
              | malformed | success => rfl
              | program noCode => exact ih _ _ _ _ (.branch cond yesCode noCode :: acc)

theorem scanRange_prefix (fuel offset ifDepth loopDepth : Nat) (wire : Bytes) (rev : List Instr) :
    scanRange fuel offset ifDepth loopDepth wire rev =
      (scanRange fuel offset ifDepth loopDepth wire []).prepend rev.reverse :=
  scanRange_append fuel offset ifDepth loopDepth wire [] rev

theorem scanRange_cons_program_iff (fuel offset ifDepth loopDepth : Nat) (wire : Bytes)
    (i : Instr) (code : List Instr) :
    scanRange fuel offset ifDepth loopDepth wire [i] = .program code ↔
      ∃ tail, scanRange fuel offset ifDepth loopDepth wire [] = .program tail ∧ code = i :: tail := by
  rw [scanRange_prefix]
  cases scanRange fuel offset ifDepth loopDepth wire [] <;> simp [ScanResult.prepend, eq_comm]

end RegScript.Wire
