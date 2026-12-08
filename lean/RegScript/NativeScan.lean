import RegScript.CWalkProgress
import RegScript.FrameGeometry
import RegScript.ScanEquation

namespace RegScript.Native.Scan
open Wire

/-- Live C frame fields observed during preflight. A REPEAT is visited once. -/
structure Saved where
  loop : Bool
  resume : Nat
  parentEnd : Nat

structure State where
  pc : Nat
  limit : Nat
  frames : List Saved

private def loops (fs : List Saved) := fs.countP (·.loop)
private def ifs (fs : List Saved) := fs.countP (!·.loop)
private def bytes (wire : Bytes) (pc limit : Nat) := (wire.drop pc).take (limit - pc)

private theorem bytes_split (wire : Bytes) (pc limit : Nat) (a b : Bytes)
    (hpc : pc ≤ limit) (limitBound : limit ≤ wire.length) (h : bytes wire pc limit = a ++ b) :
    bytes wire pc (pc + a.length) = a ∧ bytes wire (pc + a.length) limit = b ∧
    pc + a.length ≤ limit := by
  have lens := congrArg List.length h
  simp [bytes, Nat.min_eq_left (show limit - pc ≤ wire.length - pc by omega)] at lens
  have hab : a.length ≤ limit - pc := by omega
  have left := congrArg (List.take a.length) h
  have right := congrArg (List.drop a.length) h
  simp [bytes, List.take_take, Nat.min_eq_left hab] at left
  simp [bytes, List.drop_take, List.drop_drop] at right
  exact ⟨by simpa [bytes] using left, by simpa [bytes, Nat.sub_sub] using right, by omega⟩

/-- The still-unscanned false arm, then everything after the enclosing IF
or REPEAT. A zero-length interval contributes a completed scan. -/
private def savedResult (wire : Bytes) (limit : Nat) : List Saved → PreflightResult
  | [] => .complete
  | f :: fs =>
    let rest := (scanPart (ifs fs) (loops fs) (bytes wire f.resume f.parentEnd)).continueWith
      (savedResult wire f.parentEnd fs)
    if f.loop then rest else
      (scanPart (ifs fs + 1) (loops fs) (bytes wire limit f.resume)).continueWith rest

def result (wire : Bytes) (s : State) :=
  (scanPart (ifs s.frames) (loops s.frames) (bytes wire s.pc s.limit)).continueWith
    (savedResult wire s.limit s.frames)

/-- One physical scanner step. A marked return is terminal; otherwise the
next cursor and stack are the fields consumed by the following step. -/
def step (wire : Bytes) (s : State) : Sum PreflightResult State :=
  if s.pc = s.limit then
    match s.frames with
    | [] => .inl .complete
    | f :: fs =>
      if !f.loop && s.pc < f.resume then .inr {s with limit := f.resume}
      else .inr ⟨f.resume, f.parentEnd, fs⟩
  else
    match bytes wire s.pc s.limit with
    | [] => .inl .malformed
    | header :: tail =>
      match CHeader.fromAction header tail with
      | none => .inl .malformed
      | some .success => .inl .marker
      | some (.op args _) => .inr {s with pc := s.pc + 1 + args.length}
      | some (.loop _ body _) =>
        if loops s.frames ≥ 4 then .inl .malformed else
          let start := s.pc + 3
          let stop := start + body.length
          .inr ⟨start, stop, ⟨true, stop, s.limit⟩ :: s.frames⟩
      | some (.branch _ size yes no _) =>
        if ifs s.frames ≥ 32 then .inl .malformed else
          let start := s.pc + size
          let split := start + yes.length
          .inr ⟨start, split, ⟨false, split + no.length, s.limit⟩ :: s.frames⟩

private theorem andThen_assoc (a b c : PreflightResult) :
    (a.continueWith b).continueWith c = a.continueWith (b.continueWith c) := by cases a <;> rfl

/-- The result represented by absolute native cursor and frame fields is
invariant across a continuing step, and equals the actual terminal tag. -/
theorem step_result (wire : Bytes) (s : State) (valid : s.pc ≤ s.limit) (bounded : s.limit ≤ wire.length) :
    (step wire s).elim id (result wire) = result wire s := by
  rcases s with ⟨pc, limit, fs⟩
  simp only at valid bounded
  by_cases endOfRange : pc = limit
  · subst pc
    cases fs with
    | nil => simp [step, result, bytes, scanPart_nil, savedResult, PreflightResult.continueWith]
    | cons f fs =>
      rcases f with ⟨isLoop, resume, parentEnd⟩
      cases isLoop
      · by_cases next : limit < resume
        · simp [step, result, bytes, savedResult, next, scanPart_nil, ifs, loops,
            PreflightResult.continueWith]
        · have small : resume - limit = 0 := by omega
          simp [step, result, bytes, savedResult, next, small, scanPart_nil, PreflightResult.continueWith]
      · simp [step, result, bytes, savedResult, scanPart_nil, PreflightResult.continueWith]
  · have positive : pc < limit := by omega
    have hasBytes : (bytes wire pc limit).length = limit - pc := by
      simp [bytes, Nat.min_eq_left (show limit - pc ≤ wire.length - pc by omega)]
    cases source : bytes wire pc limit with
    | nil => simp [source] at hasBytes; omega
    | cons header tail =>
      rw [step]
      simp only [endOfRange, ↓reduceIte, source, CHeader.fromAction_eq]
      simp only [result, source, scanPart_cons]
      cases fr : frame header tail with
      | none => rfl
      | some instr =>
        have partitions := frame_partitions _ _ _ fr
        cases instr with
        | success => rfl
        | op args rest =>
          change tail = args ++ rest at partitions
          have ⟨_, remaining, _⟩ := bytes_split wire pc limit (header :: args) rest valid bounded
            (by simpa [partitions] using source)
          simpa [result, Nat.add_assoc, Nat.add_comm 1] using congrArg
            (fun bs => (scanPart (ifs fs) (loops fs) bs).continueWith (savedResult wire limit fs)) remaining
        | loop count body rest =>
          by_cases full : loops fs ≥ 4
          · simp [full, PreflightResult.continueWith]
          obtain ⟨pre, plen, part⟩ := partitions
          obtain ⟨_, afterHeader, within⟩ := bytes_split wire pc limit (header :: pre) (body ++ rest)
            valid bounded (by simpa [part] using source)
          simp [plen] at afterHeader within
          obtain ⟨inside, afterBody, _⟩ := bytes_split _ _ _ _ _ within bounded afterHeader
          simp only [full, ↓reduceIte, Sum.elim_inr]
          simp [result, inside, afterBody, savedResult, ifs, loops, andThen_assoc]
        | branch cond size yes no rest =>
          by_cases full : ifs fs ≥ 32
          · simp [full, PreflightResult.continueWith]
          obtain ⟨pre, plen, part⟩ := partitions
          obtain ⟨_, afterHeader, within⟩ := bytes_split wire pc limit (header :: pre) (yes ++ (no ++ rest))
            valid bounded (by simpa [part] using source)
          have len : (header :: pre).length = size := by simp; omega
          rw [len] at afterHeader within
          obtain ⟨left, afterYes, boundYes⟩ := bytes_split _ _ _ _ _ within bounded afterHeader
          obtain ⟨right, afterNo, _⟩ := bytes_split _ _ _ _ _ boundYes bounded afterYes
          simp only [full, ↓reduceIte, Sum.elim_inr]
          simp [result, left, right, afterNo, savedResult, ifs, loops, andThen_assoc]

private def chain (size hi : Nat) : List Saved → Prop
  | [] => hi ≤ size
  | f :: fs => hi ≤ f.resume ∧ f.resume ≤ f.parentEnd ∧ chain size f.parentEnd fs

private theorem headBound {size hi : Nat} {fs : List Saved} (h : chain size hi fs) : hi ≤ size := by
  induction fs generalizing hi with
  | nil => exact h
  | cons f fs ih =>
    obtain ⟨a, b, tail⟩ := h
    exact Nat.le_trans a (Nat.le_trans b (ih tail))

private theorem count_depth (fs : List Saved) : ifs fs + loops fs = fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨isLoop, resume, parentEnd⟩
    cases isLoop <;> simp [ifs, loops] at * <;> omega

private def Valid (size : Nat) (s : State) :=
  s.pc ≤ s.limit ∧ chain size s.limit s.frames ∧ ifs s.frames ≤ 32 ∧ loops s.frames ≤ 4

private def rank (size : Nat) (s : State) :=
  scanRank size s.pc s.frames.length (s.pc = s.limit)

private theorem advance_rank (size : Nat) (s t : State) (ht : Valid size t) (advance : s.pc < t.pc) :
    rank size t < rank size s := by
  obtain ⟨a, b, c, d⟩ := ht
  have := headBound b
  have := count_depth t.frames
  have := Bool.toNat_le (decide (t.pc = t.limit))
  simp only [rank, scanRank]
  omega

private theorem advancing {size : Nat} {s t : State} (move : s.pc < t.pc) (h : Valid size t) :
    Valid size t ∧ rank size t < rank size s := ⟨h, advance_rank size s t h move⟩

private theorem progress (wire : Bytes) (s t : State) (ok : Valid wire.length s)
    (move : step wire s = .inr t) : Valid wire.length t ∧ rank wire.length t < rank wire.length s := by
  rcases s with ⟨pc, hi, fs⟩
  obtain ⟨valid, links, idepth, ldepth⟩ := ok
  simp only at valid links idepth ldepth
  have hiBound := headBound links
  by_cases endOfRange : pc = hi
  · subst pc
    cases fs with
    | nil => simp [step] at move
    | cons f fs =>
      obtain ⟨a,b,c⟩ := links
      rcases f with ⟨isLoop, resume, parentEnd⟩
      cases isLoop
      · by_cases stop : hi < resume
        · simp [step, stop] at move
          subst t
          refine ⟨⟨by omega, ⟨Nat.le_refl _, b, c⟩, idepth, ldepth⟩, ?_⟩
          simp [rank, scanRank, Nat.ne_of_lt stop]
        · simp [step, stop] at move
          subst t
          have hr : hi = resume := by dsimp at a; omega
          subst hi
          simp [Valid, rank, scanRank, ifs, loops] at *
          exact ⟨⟨b, c, by omega, by omega⟩, by have := Bool.toNat_le (decide (resume = parentEnd)); omega⟩
      · simp [step] at move
        subst t
        have next : Valid wire.length ⟨resume, parentEnd, fs⟩ := by
          simp [Valid, ifs, loops] at *
          exact ⟨b, c, by omega, by omega⟩
        refine ⟨next, ?_⟩
        by_cases moving : hi < resume
        · exact advance_rank _ _ _ next moving
        have hr : hi = resume := by dsimp at a; omega
        subst hi
        have := Bool.toNat_le (decide (resume = parentEnd))
        simp [rank, scanRank]; omega
  · simp only [step, endOfRange, ↓reduceIte, CHeader.fromAction_eq] at move
    cases source : bytes wire pc hi with
    | nil => simp [source] at move
    | cons head tail =>
      simp only [source] at move
      have width := congrArg List.length source
      simp [bytes, Nat.min_eq_left (show hi - pc ≤ wire.length - pc by omega)] at width
      cases fr : frame head tail with
      | none => simp [fr] at move
      | some f =>
        have parts := frame_partitions _ _ _ fr
        cases f with
        | success => simp [fr] at move
        | op args rest =>
          simp [fr] at move; subst t
          change tail = args ++ rest at parts
          have n := congrArg List.length parts
          simp only [List.length_append] at n
          have next : Valid wire.length ⟨pc+1+args.length, hi, fs⟩ :=
            ⟨by dsimp; omega, links, idepth, ldepth⟩
          exact ⟨next, advance_rank _ _ _ next (by dsimp; omega)⟩
        | loop count body rest =>
          by_cases full : loops fs ≥ 4
          · simp [fr, full] at move
          simp [fr, full] at move; subst t
          obtain ⟨pre, plen, part⟩ := parts
          have n := congrArg List.length part
          simp only [List.length_append, plen] at n
          apply advancing (by dsimp; omega)
          simp only [Valid, chain]
          refine ⟨by omega, ⟨Nat.le_refl _, by omega, links⟩, ?_, ?_⟩ <;>
            simp [ifs, loops] at * <;> omega
        | branch cond size yes no rest =>
          by_cases full : ifs fs ≥ 32
          · simp [fr, full] at move
          simp [fr, full] at move; subst t
          obtain ⟨pre, plen, part⟩ := parts
          have n := congrArg List.length part
          simp only [List.length_append] at n
          apply advancing (by dsimp; omega)
          simp only [Valid, chain]
          refine ⟨by omega, ⟨by omega, by omega, links⟩, ?_, ?_⟩ <;>
            simp [ifs, loops] at * <;> omega

/-- Execute the absolute-cursor scanner with a bound on native transitions. -/
def run (wire : Bytes) : Nat → State → Option PreflightResult
  | 0, _ => none
  | fuel+1, s => match step wire s with
    | .inl outcome => some outcome
    | .inr next => run wire fuel next

private theorem run_correct (wire : Bytes) (fuel : Nat) (s : State)
    (safe : Valid wire.length s) (enough : rank wire.length s < fuel) :
    run wire fuel s = some (result wire s) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [run]
    have meaning := step_result wire s safe.1 (headBound safe.2.1)
    cases h : step wire s with
    | inl tag => rw [h] at meaning; exact congrArg some meaning
    | inr next =>
      obtain ⟨valid, less⟩ := progress wire s next safe h
      rw [h] at meaning
      exact (ih next valid (by omega)).trans (congrArg some meaning)

def initial (wire : Bytes) : State := ⟨0, wire.length, []⟩

def classify (wire : Bytes) := run wire (74 * wire.length + 2) (initial wire)

/-- The absolute reader and C preflight frame representation always terminate
with the reference scanner's tag on arbitrary wire programs. -/
theorem classify_eq (wire : Bytes) :
    classify wire =
      some (PreflightResult.ofScan (Wire.scan wire)) := by
  have ok : Valid wire.length (initial wire) := ⟨Nat.zero_le _, Nat.le_refl _, by simp [initial, ifs], by simp [initial, loops]⟩
  rw [classify, run_correct wire _ _ ok (by cases wire <;> simp [rank, scanRank, initial, Nat.mul_comm])]
  rw [← preflight_eq wire]
  change some ((scanPart 0 0 (bytes wire 0 wire.length)).continueWith .complete) = some (preflight wire)
  rw [show bytes wire 0 wire.length = wire by simp [bytes]]
  change some ((preflight wire).continueWith .complete) = some (preflight wire)
  cases preflight wire <;> rfl

end RegScript.Native.Scan
