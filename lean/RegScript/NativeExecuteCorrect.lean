import RegScript.Execute
import RegScript.NativeExecute
import RegScript.NativeScan
import RegScript.ScanPrefix

namespace RegScript.Native.Execute
open Wire VM

private abbrev rep (limit stop len : Nat) (ords : List Nat) (left : Nat) : Saved :=
  ⟨limit, stop, ords.headD 0, len, left⟩

private theorem restore_outer (i : Nat) (outer : List Nat) :
    restore (outer.headD 0) (i :: outer) = outer := by cases outer <;> rfl

private theorem run_visits (ctx : Context) (wire : Bytes) (start len hi : Nat) (fs : List Saved)
    (outer : List Nat) (exec : Nat → Machine → Option Machine)
    (body_eq : ∀ i n s, i+n+1 ≤ 256 →
      let stop := start + len
      let frames := rep hi stop len outer (n+1) :: fs
      run ctx wire ⟨start, stop, frames, i :: outer⟩ s =
        (exec i s).bind (run ctx wire ⟨stop, stop, frames, i :: outer⟩))
    (i n : Nat) (s : Machine) (room : i + n + 1 ≤ 256) :
    let stop := start + len
    run ctx wire ⟨start, stop, rep hi stop len outer (n+1) :: fs, i :: outer⟩ s =
      ((List.range' i (n+1)).foldlM (fun st j => exec j st) s).bind
        (run ctx wire ⟨stop, hi, fs, outer⟩) := by
  dsimp only at body_eq ⊢
  induction n generalizing i s with
  | zero =>
    rw [body_eq _ _ _ room, List.range'_succ, List.foldlM_cons]
    cases h : exec i s with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      rw [run]
      simp only [↓reduceDIte, resume, restore_outer]
      rfl
  | succ n ih =>
    rw [body_eq _ _ _ room, List.range'_succ, List.foldlM_cons]
    cases h : exec i s with
    | none => rfl
    | some s =>
      simp only [Option.bind_some]
      rw [run]
      simp only [↓reduceDIte, resume, List.headD_cons, List.tail_cons, Nat.add_sub_cancel_right]
      rw [Nat.mod_eq_of_lt (show i + 1 < 256 by omega)]
      exact ih (i+1) s (by omega)

private abbrev branchFrame (hi stop : Nat) : Saved := ⟨hi,stop,0,0,0⟩

private theorem branch_pop (ctx : Context) (wire : Bytes) (endArm stop hi : Nat)
    (fs : List Saved) (ords : List Nat) :
    run ctx wire ⟨endArm, endArm, branchFrame hi stop :: fs, ords⟩ =
      run ctx wire ⟨stop, hi, fs, ords⟩ := by
  funext st
  rw [run]
  simp [resume]

/-- Run one admitted physical interval up to its boundary, with arbitrary
outer frames and machine state. The resulting native continuation handles
that boundary or propagates the same failure as decoded execution. -/
theorem range_eq (ctx : Context) (wire : Bytes) (root : List Instr)
    (admitted : scan wire = .program root) (size : wire.length ≤ 4000000) (fuel pc hi : Nat) (fs : List Saved) (bytes : Bytes)
    (code : List Instr) (parsed : scanRange fuel pc (ifs fs) (loops fs) bytes [] = .program code)
    (valid : pc ≤ hi) (bounded : hi ≤ wire.length) (view : rangeBytes wire pc hi = bytes)
    (ords : List Nat) (s : Machine) (interval : Interval root code ords) :
    run ctx wire ⟨pc, hi, fs, ords⟩ s =
      (execCode ctx ⟨root, wire.length, ords⟩ code s).bind (run ctx wire ⟨hi, hi, fs, ords⟩) := by
  induction fuel generalizing pc hi fs bytes code ords s with
  | zero =>
    have width := congrArg List.length view
    simp [rangeBytes, Nat.min_eq_left (show hi-pc ≤ wire.length-pc by omega)] at width
    cases bytes with
    | nil =>
      have eq : pc = hi := by simp at width; omega
      simp [scanRange] at parsed
      subst code; subst hi; rfl
    | cons => simp [scanRange] at parsed
  | succ fuel ih =>
    have width := congrArg List.length view
    simp [rangeBytes, Nat.min_eq_left (show hi-pc ≤ wire.length-pc by omega)] at width
    cases bytes with
    | nil =>
      have eq : pc = hi := by simp at width; omega
      simp [scanRange] at parsed
      subst code; subst hi; rfl
    | cons head tail =>
      have ne : pc ≠ hi := by simp at width; omega
      rw [scanRange] at parsed
      rw [run]
      simp only [ne, ↓reduceDIte]
      rw [view]
      simp only
      rw [CHeader.fromAction_eq]
      cases fr : frame head tail with
      | none => simp [fr] at parsed
      | some f =>
        have parts := frame_partitions _ _ _ fr
        cases f with
        | success => simp [fr] at parsed
        | op args rest =>
          simp only [fr] at parsed
          obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
          obtain ⟨_, after, fits⟩ := rangeBytes_split wire pc hi (head :: args) rest valid bounded
            (by simpa [show tail = args ++ rest from parts] using view)
          simp only [List.length_cons] at after fits
          rw [execCode, execInstr]
          cases charged : s.debit 1 with
          | none => rfl
          | some paid =>
            simp only [bind, Option.bind_some, Walker.stepWithSite_eq ctx wire root ords pc head args paid _
              (Native.selectAt_eq wire root admitted size interval)]
            cases action : (if head.toNat / 16 = 11 then
              policy ctx ⟨root, wire.length, ords⟩ pc (head.toNat % 16) args paid
              else base ctx ords.head? head args paid) with
            | none => rfl
            | some next =>
              exact ih _ _ _ _ _ decoded (by omega) bounded
                (by simpa [Nat.add_assoc, Nat.add_comm 1] using after) _ next interval.rest
        | branch cond size yes no rest =>
          by_cases full : ifs fs ≥ 32
          · simp [fr, full] at parsed
          simp only [fr, full, ↓reduceIte] at parsed
          cases hy : scanRange fuel (pc+size) (ifs fs+1) (loops fs) yes [] <;> simp only [hy] at parsed
          case malformed => contradiction
          case success => contradiction
          case program yesCode =>
            cases hn : scanRange fuel (pc+size+yes.length) (ifs fs+1) (loops fs) no [] <;>
              simp only [hn] at parsed
            case malformed => contradiction
            case success => contradiction
            case program noCode =>
              obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
              obtain ⟨pre, plen, part⟩ := parts
              obtain ⟨_, afterHeader, within⟩ := rangeBytes_split wire pc hi (head :: pre) (yes ++ (no ++ rest))
                valid bounded (by simpa [part] using view)
              have len : (head :: pre).length = size := by simp; omega
              rw [len] at afterHeader within
              obtain ⟨lhs, afterYes, yBound⟩ := rangeBytes_split _ _ _ _ _ within bounded afterHeader
              obtain ⟨rhs, next, nBound⟩ := rangeBytes_split _ _ _ _ _ yBound bounded afterYes
              let stop := pc + size + yes.length + no.length
              have arm (a b : Nat) (armBytes : Bytes) (armCode : List Instr) (ab : a ≤ b) (bh : b ≤ hi)
                  (slice : rangeBytes wire a b = armBytes)
                  (scanned : scanRange fuel a (ifs fs + 1) (loops fs) armBytes [] = .program armCode)
                  (place : Interval root armCode ords) (st : Machine) :
                  run ctx wire ⟨a, b, branchFrame hi stop :: fs, ords⟩ st =
                    ((execCode ctx ⟨root,wire.length,ords⟩ armCode st).bind
                      (execCode ctx ⟨root,wire.length,ords⟩ suffix)).bind
                      (run ctx wire ⟨hi, hi, fs, ords⟩) := by
                rw [ih a b (branchFrame hi stop :: fs) armBytes armCode (by simpa [ifs, loops] using scanned)
                  ab (Nat.le_trans bh bounded) slice ords st place, branch_pop, Option.bind_assoc]
                exact congrArg _ (funext (fun st => ih _ _ _ _ _ decoded nBound bounded next ords st interval.rest))
              rw [execCode, execInstr]
              cases charge : s.debit 1 with
              | none => rfl
              | some paid =>
                have depth : ifs fs < 32 := by omega
                simp only [bind, Option.bind_some, guard, depth, if_true, pure]
                cases get : paid.source ords.head? cond with
                | none => rfl
                | some v =>
                  cases v with
                  | nil => exact arm _ _ _ _ (by omega) nBound rhs hn interval.no paid
                  | cons key more =>
                    by_cases ok : key = 1
                    · subst key
                      cases more with
                      | nil => exact arm _ _ _ _ (by omega) yBound lhs hy interval.yes paid
                      | cons => rfl
                    · simp [ok]

        | loop count body rest =>
          by_cases full : loops fs ≥ 4
          · simp [fr, full] at parsed
          simp only [fr, full, ↓reduceIte] at parsed
          cases hb : scanRange fuel (pc+3) (ifs fs) (loops fs+1) body [] <;> simp only [hb] at parsed
          case malformed => contradiction
          case success => contradiction
          case program bodyCode =>
            obtain ⟨suffix, decoded, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
            obtain ⟨pre, plen, part⟩ := parts
            obtain ⟨_, afterHeader, within⟩ := rangeBytes_split wire pc hi (head :: pre) (body ++ rest)
              valid bounded (by simpa [part] using view)
            simp only [List.length_cons, plen] at afterHeader within
            obtain ⟨inside, afterBody, endBound⟩ := rangeBytes_split _ _ _ _ _ within bounded afterHeader
            let start := pc + 3
            let stop := start + body.length
            let bodyRun := fun i => execCode ctx ⟨root,wire.length,i :: ords⟩ bodyCode
            have visit (i n : Nat) (st : Machine) (room : i+n+1 ≤ 256) :
                let frames := rep hi stop body.length ords (n+1) :: fs
                run ctx wire ⟨start, stop, frames, i :: ords⟩ st =
                  (bodyRun i st).bind (run ctx wire ⟨stop, stop, frames, i :: ords⟩) := by
              apply ih _ _ _ _ _ _ (by dsimp [stop]; omega) (Nat.le_trans endBound bounded) inside _ _ (interval.body i (by omega))
              simpa [ifs, loops, rep] using hb
            rw [execCode, execInstr]
            cases charge : s.debit 1 with
            | none => rfl
            | some paid =>
              have depth : loops fs < 4 := by omega
              simp only [bind, Option.bind_some, depth, decide_true, Bool.true_and]
              by_cases allowed : count.toNat ≥ 2 && body.length > 0
              · cases hcount : count.toNat with
                | zero => simp [hcount] at allowed
                | succ n =>
                  rw [hcount] at allowed
                  simp only [guard, allowed, if_true, pure, Option.bind_some]
                  cases copy : paid.debit (units body.length) with
                  | none => rfl
                  | some ready =>
                    simp only [Option.bind_some, repeatBody, List.range_eq_range']
                    rw [run_visits ctx wire start body.length hi fs ords bodyRun visit 0 n ready (by have := count.toNat_lt; omega),
                      Option.bind_assoc]
                    exact congrArg _ (funext (fun st => ih _ _ _ _ _ decoded endBound bounded afterBody ords st interval.rest))
              · simp only [guard, allowed]; rfl

/-- The native-shaped interpreter with absolute cursors, live frames and
ordinals agrees on the full machine result for every admitted program. -/
theorem run_program (ctx : Context) (wire : Bytes) (code : List Instr) (st : Machine)
    (scanned : scan wire = .program code) (size : wire.length ≤ 4000000) :
    run ctx wire ⟨0, wire.length, [], []⟩ st = execCode ctx (.start wire code) code st := by
  rw [range_eq ctx wire code scanned size wire.length 0 wire.length [] wire code scanned
    (Nat.zero_le _) (Nat.le_refl _) (by simp [rangeBytes]) [] st .top]
  have done : run ctx wire ⟨wire.length, wire.length, [], []⟩ = some := by
    funext s
    rw [run]
    simp
  rw [done, Option.bind_fun_some]

/-- Preflight and execute the physical frames under the logical ordinary
opcode contract. The native work and clean-exit projection is VM.finish. -/
def evalLeaf (ctx : Context) (wire stream : Bytes) (budget : Nat) : Option VM.Result :=
  match Native.Scan.classify wire with
  | some .complete => (run ctx wire ⟨0, wire.length, [], []⟩ {stream, work := budget}).bind finish
  | some .marker => some .marker
  | _ => none

theorem evalLeaf_eq (ctx : Context) (wire stream : Bytes) (budget : Nat) (size : wire.length ≤ 4000000) :
    evalLeaf ctx wire stream budget = VM.evalLeaf ctx wire stream budget := by
  unfold evalLeaf VM.evalLeaf
  rw [Native.Scan.classify_eq]
  cases h : scan wire with
  | malformed | success => rfl
  | program code =>
    simp only [PreflightResult.ofScan]
    rw [run_program ctx wire code _ h size]

end RegScript.Native.Execute
