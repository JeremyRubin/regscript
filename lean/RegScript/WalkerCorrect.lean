import RegScript.Preflight
import RegScript.ScanPrefix
import RegScript.Walker
import RegScript.WalkerStep

namespace RegScript.Walker
open Wire VM

/-- Iteration frames implement the reference left fold, including its first
failure, starting at any ordinal and followed by any pending continuation. -/
private theorem run_visits (step : AtomStep) (fuel off : Nat) (ords : List Nat) (body : Bytes)
    (exec : Nat → Machine → Option Machine)
    (body_eq : ∀ i ts st, run decodeFrame step (.range fuel off (i :: ords) body :: ts) st =
      (exec i st).bind (run decodeFrame step ts))
    (i n : Nat) (ts : List Task) (st : Machine) :
    run decodeFrame step (.visits fuel off ords body i n :: ts) st =
      ((List.range' i n).foldlM (fun s j => exec j s) st).bind (run decodeFrame step ts) := by
  induction n generalizing i st with
  | zero => rw [run]; rfl
  | succ n ih =>
    rw [run, body_eq, List.range'_succ, List.foldlM_cons]
    cases h : exec i st with
    | none => rfl
    | some next => exact ih (i + 1) next

/-- A successfully scanned range runs the same instruction sequence from any
machine state, then resumes exactly the supplied pending stack. -/
theorem run_range_eq (ctx : Context) (wire : Bytes) (root : List Instr)
    (admitted : scan wire = .program root)
    (fuel off di dl : Nat) (bytes : Bytes) (code : List Instr)
    (parsed : scanRange fuel off di dl bytes [] = .program code)
    (ords : List Nat) (ts : List Task) (st : Machine) :
    run decodeFrame (step ctx wire) (.range fuel off ords bytes :: ts) st =
      (execCode ctx ⟨root, wire.length, ords⟩ code st).bind (run decodeFrame (step ctx wire) ts) := by
  induction fuel generalizing off di dl bytes code ords ts st with
  | zero =>
    cases bytes with
    | nil => simp [scanRange] at parsed; subst code; rw [run, execCode]; rfl
    | cons => simp [scanRange] at parsed
  | succ fuel ih =>
    cases bytes with
    | nil => simp [scanRange] at parsed; subst code; rw [run, execCode]; rfl
    | cons header tail =>
      rw [scanRange] at parsed
      rw [run]
      simp only [decodeFrame_eq]
      cases frameEq : Wire.frame header tail with
      | none => simp [frameEq] at parsed
      | some fr =>
        cases fr with
        | success => simp [frameEq] at parsed
        | op args rest =>
          simp only [frameEq] at parsed
          obtain ⟨suffix, hrest, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
          rw [execCode, execInstr]
          cases charged : st.debit 1 with
          | none => rfl
          | some paid =>
            simp only [bind, Option.bind, step_eq ctx wire root admitted]
            cases next : (if header.toNat / 16 = 11 then
                policy ctx ⟨root, wire.length, ords⟩ off (header.toNat % 16) args paid
              else base ctx ords.head? header args paid) with
            | none => rfl
            | some s => exact ih _ _ _ _ _ hrest _ _ s
        | branch sel size yes no rest =>
          simp only [frameEq] at parsed
          split at parsed
          · contradiction
          · cases hy : scanRange fuel (off + size) (di + 1) dl yes [] <;> simp only [hy] at parsed
            case malformed => contradiction
            case success => contradiction
            case program yesCode =>
              cases hn : scanRange fuel (off + size + yes.length) (di + 1) dl no [] <;>
                simp only [hn] at parsed
              case malformed => contradiction
              case success => contradiction
              case program noCode =>
                obtain ⟨suffix, hrest, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
                rw [execCode, execInstr]
                cases charged : st.debit 1 with
                | none => rfl
                | some paid =>
                  simp only [bind, Option.bind_some]
                  cases source : paid.source ords.head? sel with
                  | none => rfl
                  | some value =>
                    cases value with
                    | nil =>
                      simp only [Option.bind_some]
                      rw [ih _ _ _ _ _ hn, Option.bind_assoc]
                      exact congrArg _ (funext (fun s => ih _ _ _ _ _ hrest _ _ s))
                    | cons b bs =>
                      by_cases ok : b = 1
                      · subst b
                        cases bs with
                        | nil =>
                          simp only [Option.bind_some]
                          rw [ih _ _ _ _ _ hy, Option.bind_assoc]
                          exact congrArg _ (funext (fun s => ih _ _ _ _ _ hrest _ _ s))
                        | cons => rfl
                      · simp [ok]
        | loop count body rest =>
          simp only [frameEq] at parsed
          split at parsed
          · contradiction
          · cases hb : scanRange fuel (off + 3) di (dl + 1) body [] <;> simp only [hb] at parsed
            case malformed => contradiction
            case success => contradiction
            case program bodyCode =>
              obtain ⟨suffix, hrest, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
              rw [execCode, execInstr]
              cases charged : st.debit 1 with
              | none => rfl
              | some paid =>
                simp only [bind, Option.bind_some]
                by_cases valid : count.toNat ≥ 2 && body.length > 0
                · cases copy : paid.debit (units body.length) with
                  | none => simp only [valid, guard, if_true, pure, Option.bind_some, Option.bind_none]
                  | some ready =>
                    simp only [valid, guard, if_true, pure, Option.bind_some,
                      repeatBody, List.range_eq_range']
                    rw [run_visits (exec := fun i => execCode ctx ⟨root, wire.length, i :: ords⟩ bodyCode)
                      (body_eq := fun i ts st => ih _ _ _ _ _ hb (i :: ords) ts st), Option.bind_assoc]
                    exact congrArg _ (funext (fun s => ih _ _ _ _ _ hrest _ _ s))
                · simp only [guard, valid]; rfl

end RegScript.Walker
