import RegScript.CSourceLookbackScanHeader
import RegScript.NativeScan
import RegScript.NativeReceipt

namespace RegScript.CSource.Lookback

open LZ4Block (Bytes)
open Native.Scan (Saved ifs loops)

structure StructuralState where
  reader : ScanPosition
  limit : Nat
  frames : List Saved

inductive ScanMove where
  | done (tag : Wire.PreflightResult) (pos : ScanPosition)
  | more (next : StructuralState)

def ScanMove.position : ScanMove → ScanPosition
  | .done _ pos => pos
  | .more next => next.reader

private def atRangeEnd (s : StructuralState) : ScanMove :=
  match s.frames with
  | [] => .done .complete s.reader
  | f :: fs =>
    if !f.loop && s.reader.pos < f.resume then .more {s with limit := f.resume}
    else .more ⟨{s.reader with pos := f.resume}, f.parentEnd, fs⟩

private def afterHeader (s : StructuralState) (header : ScannerHeader) (pos : ScanPosition) :
    Option ScanMove :=
  match header with
  | .plain => some (.more {s with reader := pos})
  | .marker => some (.done .marker pos)
  | .loop _ length =>
    if pos.pos + length ≤ s.limit then
      let endPos := pos.pos + length
      some (.more ⟨pos, endPos, ⟨true, endPos, s.limit⟩ :: s.frames⟩)
    else none
  | .branch _ yes no =>
    let split := pos.pos + yes
    let resume := split + no
    if resume ≤ s.limit then some (.more ⟨pos, split, ⟨false, resume, s.limit⟩ :: s.frames⟩)
    else none

private def readHeader (s : StructuralState) := scanHeaderRead (ifs s.frames) (loops s.frames)

/-- Decode the structure from contiguous bytes. As in the C scan, a
repeat body is entered once and both arms of an IF are examined. -/
def stepFlat (program : Bytes) (width : Nat) (s : StructuralState) : Option ScanMove :=
  if s.reader.pos = s.limit then some (atRangeEnd s)
  else do
    let (header, pos) ← (readHeader s).flat program width s.limit s.reader
    afterHeader s header pos

/-- The patched scan's corresponding step, with the real frame requests
projected to the logical slot and work balance. -/
def stepFramed (tariff : Nat → Option FrameTariff) (program : Bytes) (width : Nat)
    (s : StructuralState) (meterState : ReadMeter) : Option (ScanMove × ReadMeter) :=
  if s.reader.pos = s.limit then some (atRangeEnd s, meterState)
  else do
    let (header, pos, next) ← (readHeader s).framed tariff program width s.limit true s.reader meterState
    let move ← afterHeader s header pos
    pure (move, next)

private def chain (size limit : Nat) : List Saved → Prop
  | [] => limit ≤ size
  | f :: fs => limit ≤ f.resume ∧ f.resume ≤ f.parentEnd ∧ chain size f.parentEnd fs

private theorem chain_bound {size limit : Nat} {frames : List Saved}
    (valid : chain size limit frames) : limit ≤ size := by
  induction frames generalizing limit with
  | nil => exact valid
  | cons _ _ ih => exact Nat.le_trans valid.1 (Nat.le_trans valid.2.1 (ih valid.2.2))

structure StructuralState.Valid (size width : Nat) (s : StructuralState) : Prop where
  inside : s.reader.pos ≤ s.limit
  ranges : chain size s.limit s.frames
  branchDepth : ifs s.frames ≤ 32
  loopDepth : loops s.frames ≤ 4
  prefixBound : s.reader.visited ≤ frameCount s.reader.pos width

private def rank (size : Nat) (s : StructuralState) :=
  Native.scanRank size s.reader.pos s.frames.length (s.reader.pos = s.limit)

private theorem rank_forward {size width : Nat} {s next : StructuralState}
    (safe : StructuralState.Valid size width next) (progress : s.reader.pos < next.reader.pos) :
    rank size next < rank size s := by
  have cursorBound := Nat.le_trans safe.inside (chain_bound safe.ranges)
  have branch := safe.branchDepth
  have loopDepth := safe.loopDepth
  have depth := Native.Scan.count_depth next.frames
  have tail := Bool.toNat_le (decide (next.reader.pos = next.limit))
  simp only [rank, Native.scanRank]
  omega

private def MoveValid (size width : Nat) (s : StructuralState) (move : ScanMove) : Prop :=
  s.reader.visited ≤ move.position.visited ∧
    move.position.visited ≤ frameCount move.position.pos width ∧
    move.position.pos ≤ size ∧
    match move with
    | .done _ _ => True
    | .more next => StructuralState.Valid size width next ∧ rank size next < rank size s

private theorem move_valid {size width : Nat} {s next : StructuralState}
    (valid : StructuralState.Valid size width next) (visit : s.reader.visited ≤ next.reader.visited)
    (smaller : rank size next < rank size s) : MoveValid size width s (.more next) :=
  ⟨visit, valid.prefixBound, Nat.le_trans valid.inside (chain_bound valid.ranges), valid, smaller⟩

private theorem end_valid {size width : Nat} {s : StructuralState}
    (safe : StructuralState.Valid size width s) (atEnd : s.reader.pos = s.limit) :
    MoveValid size width s (atRangeEnd s) := by
  cases frames : s.frames with
  | nil =>
    simp only [atRangeEnd, frames, MoveValid, ScanMove.position, Nat.le_refl, true_and, and_true]
    exact ⟨safe.prefixBound, Nat.le_trans safe.inside (chain_bound safe.ranges)⟩
  | cons f fs =>
    have link := safe.ranges
    rw [frames] at link
    obtain ⟨lower, parent, outer⟩ := link
    have prefixBound := safe.prefixBound
    have branch := safe.branchDepth
    have loopsBound := safe.loopDepth
    simp only [atRangeEnd, frames]
    split
    · rename_i openFalse
      have below : s.reader.pos < f.resume := by simpa using (show f.loop = false ∧
        s.reader.pos < f.resume by simpa using openFalse).2
      let next : StructuralState := ⟨s.reader, f.resume, f :: fs⟩
      have valid : StructuralState.Valid size width next :=
        ⟨Nat.le_of_lt below, ⟨Nat.le_refl _, parent, outer⟩,
         by simpa [next, frames] using branch,
         by simpa [next, frames] using loopsBound, prefixBound⟩
      apply move_valid (s := s) valid (Nat.le_refl _)
      have differs : s.limit ≠ f.resume := fun eq => Nat.ne_of_lt below (atEnd.trans eq)
      simp [rank, Native.scanRank, next, frames, atEnd, differs]
    · let next : StructuralState := ⟨{s.reader with pos := f.resume}, f.parentEnd, fs⟩
      have forward : s.reader.pos ≤ f.resume := by rwa [atEnd]
      have bs : ifs fs ≤ 32 := by
        rw [frames] at branch
        cases keep : f.loop <;> simp [ifs, keep] at branch ⊢ <;> omega
      have ls : loops fs ≤ 4 := by
        rw [frames] at loopsBound
        cases keep : f.loop <;> simp [loops, keep] at loopsBound ⊢ <;> omega
      have valid : StructuralState.Valid size width next :=
        ⟨parent, outer, bs, ls, Nat.le_trans prefixBound (frameCount_mono width forward)⟩
      apply move_valid (s := s) valid (Nat.le_refl _)
      by_cases goes : s.reader.pos < f.resume
      · exact rank_forward valid goes
      · have same : f.resume = s.reader.pos := by omega
        have bit := Bool.toNat_le (decide (f.resume = f.parentEnd))
        simp only [rank, Native.scanRank, next, List.length_cons, frames, atEnd, decide_true,
          Bool.toNat_true]
        omega

private theorem header_valid {program : Bytes} {width : Nat} {s : StructuralState}
    {header : ScannerHeader} {pos : ScanPosition} {move : ScanMove}
    (safe : StructuralState.Valid program.length width s)
    (parsed : (readHeader s).flat program width s.limit s.reader = some (header, pos))
    (moves : afterHeader s header pos = some move) : MoveValid program.length width s move := by
  obtain ⟨_, inside, visited, prefixBound⟩ := ScanRead.flat_bounds program width s.limit _
    s.reader safe.inside safe.prefixBound (header, pos) parsed
  have forward : s.reader.pos < pos.pos := scanHeader_progress program width s.limit _ _
    s.reader safe.inside safe.prefixBound (header, pos) parsed
  have permitted : header.permitted (ifs s.frames) (loops s.frames) :=
    scanHeader_permitted program width s.limit _ _ s.reader (header, pos) parsed
  cases header with
  | plain =>
    cases moves
    have valid : StructuralState.Valid program.length width {s with reader := pos} :=
      ⟨inside, safe.ranges, safe.branchDepth, safe.loopDepth, prefixBound⟩
    exact move_valid valid visited (rank_forward valid forward)
  | marker =>
    cases moves
    exact ⟨visited, prefixBound, Nat.le_trans inside (chain_bound safe.ranges), trivial⟩
  | loop last length =>
    simp only [afterHeader] at moves
    split at moves
    · rename_i fits
      cases moves
      have valid : StructuralState.Valid program.length width
          ⟨pos, pos.pos + length, ⟨true, pos.pos + length, s.limit⟩ :: s.frames⟩ := by
        refine ⟨Nat.le_add_right _ _, ⟨Nat.le_refl _, fits, safe.ranges⟩, ?_, ?_, prefixBound⟩
        · simpa [ifs] using safe.branchDepth
        · have depth : loops s.frames < 4 := permitted
          simp [loops] at depth ⊢
          omega
      exact move_valid valid visited (rank_forward valid forward)
    · contradiction
  | branch selector yes no =>
    simp only [afterHeader] at moves
    split at moves
    · rename_i fits
      cases moves
      have valid : StructuralState.Valid program.length width
          ⟨pos, pos.pos + yes, ⟨false, pos.pos + yes + no, s.limit⟩ :: s.frames⟩ := by
        refine ⟨Nat.le_add_right _ _, ⟨Nat.le_add_right _ _, fits, safe.ranges⟩, ?_, ?_, prefixBound⟩
        · have depth : ifs s.frames < 32 := permitted
          simp [ifs] at depth ⊢
          omega
        · simpa [loops] using safe.loopDepth
      exact move_valid valid visited (rank_forward valid forward)
    · contradiction

theorem stepFlat_valid {program : Bytes} {width : Nat} {s : StructuralState} {move : ScanMove}
    (safe : StructuralState.Valid program.length width s)
    (moved : stepFlat program width s = some move) : MoveValid program.length width s move := by
  unfold stepFlat at moved
  split at moved
  · rename_i ended
    cases moved
    exact end_valid safe ended
  · cases read : (readHeader s).flat program width s.limit s.reader with
    | none => simp [read, Option.bind] at moved
    | some answer =>
      obtain ⟨header, pos⟩ := answer
      exact header_valid safe read (by simpa [read] using moved)

/-- Changing the backing reader to metered frame loads preserves the
structural transition whenever the visited prefix can be paid. -/
theorem stepFramed_eq_sweep (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (s : StructuralState) (state : ReadMeter) (minimum : 520 ≤ width)
    (safe : StructuralState.Valid program.length width s)
    (resident : PrefixResident s.reader.visited state) :
    stepFramed tariff program width s state = (do
      let move ← stepFlat program width s
      let next ← through (loadFrame tariff) move.position.visited s.reader.visited state
      pure (move, next)) := by
  by_cases ended : s.reader.pos = s.limit
  · have same : (atRangeEnd s).position.visited = s.reader.visited := by
      unfold atRangeEnd
      split
      · rfl
      · split <;> rfl
    simp [stepFlat, stepFramed, ended, same, through, through.run]
  · simp only [stepFlat, stepFramed, if_neg ended]
    rw [ScanRead.framed_eq_sweep tariff program width s.limit _ s.reader state minimum
      (chain_bound safe.ranges) safe.inside safe.prefixBound resident]
    cases decoded : (readHeader s).flat program width s.limit s.reader with
    | none => rfl
    | some answer =>
      obtain ⟨header, pos⟩ := answer
      cases interpreted : afterHeader s header pos with
      | none =>
        simp only [Bind.bind, Option.bind]
        cases through (loadFrame tariff) pos.visited s.reader.visited state <;>
          simp [interpreted]
      | some move =>
        have visited : move.position.visited = pos.visited := by
          cases header <;> simp only [afterHeader] at interpreted
          · cases interpreted; rfl
          · cases interpreted; rfl
          · split at interpreted <;> first | contradiction | (cases interpreted; rfl)
          · split at interpreted <;> first | contradiction | (cases interpreted; rfl)
        simp only [Bind.bind, Option.bind, interpreted, visited]
        cases through (loadFrame tariff) pos.visited s.reader.visited state <;> simp [interpreted]

/-- The unbounded scanner stops on malformed input or on a terminal tag.
A continuation describes exactly one iteration of the C do/while loop. -/
inductive FlatScan (program : Bytes) (width : Nat) :
    StructuralState → Option (Wire.PreflightResult × ScanPosition) → Prop where
  | reject {s} (malformed : stepFlat program width s = none) : FlatScan program width s none
  | done {s tag pos} (terminal : stepFlat program width s = some (.done tag pos)) :
      FlatScan program width s (some (tag, pos))
  | more {s next out} (move : stepFlat program width s = some (.more next))
      (rest : FlatScan program width next out) : FlatScan program width s out

/-- Every scan from a live bounded window has a terminal trace. The rank is
the physical bytes remaining weighted by the stack bound, plus room to
resume enclosing ranges at the same byte offset. -/
theorem flatScan_total (program : Bytes) (width : Nat) (s : StructuralState)
    (safe : StructuralState.Valid program.length width s) :
    ∃ out, FlatScan program width s out := by
  cases read : stepFlat program width s with
  | none => exact ⟨none, .reject read⟩
  | some move =>
    cases move with
    | done tag pos => exact ⟨some (tag, pos), .done read⟩
    | more next =>
      have ⟨live, less⟩ := (stepFlat_valid safe read).2.2.2
      obtain ⟨out, ran⟩ := flatScan_total program width next live
      exact ⟨out, .more read ran⟩
termination_by rank program.length s

theorem FlatScan.bounds {program : Bytes} {width : Nat} {s : StructuralState} {out}
    (ran : FlatScan program width s out) (safe : StructuralState.Valid program.length width s) :
    ∀ tag pos, out = some (tag, pos) →
      s.reader.visited ≤ pos.visited ∧ pos.visited ≤ frameCount program.length width := by
  induction ran with
  | reject => intro _ _ h; contradiction
  | done ended =>
    intro tag pos h
    cases h
    obtain ⟨visited, frontier, bound, _⟩ := stepFlat_valid safe ended
    exact ⟨visited, Nat.le_trans frontier (frameCount_mono width bound)⟩
  | more moved _ ih =>
    intro tag pos h
    obtain ⟨visited, _, _, live, _⟩ := stepFlat_valid safe moved
    obtain ⟨prior, bounded⟩ := ih live tag pos h
    exact ⟨Nat.le_trans visited prior, bounded⟩

theorem FlatScan.deterministic {program : Bytes} {width : Nat} {s : StructuralState}
    {left right} (first : FlatScan program width s left) (second : FlatScan program width s right) :
    left = right := by
  induction first generalizing right with
  | reject bad => cases second <;> simp_all
  | done ended => cases second <;> simp_all
  | more moved _ ih =>
    cases second with
    | reject bad => rw [bad] at moved; contradiction
    | done ended => rw [ended] at moved; cases moved
    | more moved' rest =>
      rw [moved] at moved'
      cases moved'
      exact ih rest

inductive FramedScan (tariff : Nat → Option FrameTariff) (program : Bytes) (width : Nat) :
    StructuralState → ReadMeter → Option (Wire.PreflightResult × ScanPosition × ReadMeter) → Prop where
  | reject {s state} (failed : stepFramed tariff program width s state = none) :
      FramedScan tariff program width s state none
  | done {s state tag pos after} (terminal : stepFramed tariff program width s state =
      some (.done tag pos, after)) : FramedScan tariff program width s state (some (tag, pos, after))
  | more {s state next after out}
      (move : stepFramed tariff program width s state = some (.more next, after))
      (rest : FramedScan tariff program width next after out) :
      FramedScan tariff program width s state out

/-- Realize the complete structural walk with frame loads. Its observable
outcome is the flat tag with a single ordered sweep up to the last read,
or rejection if the syntax or any required load fails. -/
theorem FlatScan.realize {program : Bytes} {width : Nat} {s : StructuralState} {flat}
    (ran : FlatScan program width s flat) (tariff : Nat → Option FrameTariff)
    (meter : ReadMeter) (minimum : 520 ≤ width) (safe : StructuralState.Valid program.length width s)
    (resident : PrefixResident s.reader.visited meter) :
    ∃ framed, FramedScan tariff program width s meter framed ∧ framed = (do
      let (tag, pos) ← flat
      let final ← through (loadFrame tariff) pos.visited s.reader.visited meter
      pure (tag, pos, final)) := by
  induction ran generalizing meter with
  | reject bad =>
    have step := stepFramed_eq_sweep tariff program width _ meter minimum safe resident
    rw [bad] at step
    exact ⟨none, .reject step, rfl⟩
  | @done s tag pos ended =>
    have step := stepFramed_eq_sweep tariff program width s meter minimum safe resident
    rw [ended] at step
    simp only [Bind.bind, Option.bind_some, ScanMove.position] at step
    cases swept : through (loadFrame tariff) pos.visited s.reader.visited meter with
    | none => exact ⟨none, .reject (by simpa [swept] using step), by simp [swept]⟩
    | some final => exact ⟨_, .done (by simpa [swept] using step), by simp [swept]⟩
  | @more s next flat moved rest ih =>
    have step := stepFramed_eq_sweep tariff program width s meter minimum safe resident
    rw [moved] at step
    simp only [Bind.bind, Option.bind_some, ScanMove.position] at step
    obtain ⟨visit, _, _, live, _⟩ := stepFlat_valid safe moved
    cases swept : through (loadFrame tariff) next.reader.visited s.reader.visited meter with
    | none =>
      refine ⟨none, .reject (by simpa [swept] using step), ?_⟩
      cases flat with
      | none => rfl
      | some result =>
        obtain ⟨tag, pos⟩ := result
        have bound := (rest.bounds live tag pos rfl).1
        simp only [Bind.bind, Option.bind_some]
        rw [through_append (loadFrame tariff) s.reader.visited next.reader.visited pos.visited
          meter visit bound, swept]
        rfl
    | some first =>
      have remains := through_resident resident visit swept
      obtain ⟨out, path, relation⟩ := ih first live remains
      refine ⟨out, .more (by simpa [swept] using step) path, ?_⟩
      rw [relation]
      cases flat with
      | none => rfl
      | some result =>
        obtain ⟨tag, pos⟩ := result
        have bound := (rest.bounds live tag pos rfl).1
        simp only [Bind.bind, Option.bind_some]
        rw [through_append (loadFrame tariff) s.reader.visited next.reader.visited pos.visited
          meter visit bound, swept]
        rfl

def initialScan (program : Bytes) : StructuralState := ⟨⟨0, 0⟩, program.length, []⟩

private theorem initialScan_valid (program : Bytes) (width : Nat) :
    StructuralState.Valid program.length width (initialScan program) :=
  ⟨Nat.zero_le _, Nat.le_refl _, by simp [initialScan, ifs], by simp [initialScan, loops], Nat.zero_le _⟩

/-- Count continuing steps in any prefix, including one that later
rejects on a malformed operand or an unaffordable frame. -/
inductive ScanContinuations (tariff : Nat → Option FrameTariff) (program : Bytes) (width : Nat) :
    StructuralState → ReadMeter → Nat → Prop where
  | stop (s state) : ScanContinuations tariff program width s state 0
  | more {s state next ready count}
      (step : stepFramed tariff program width s state = some (.more next, ready))
      (rest : ScanContinuations tariff program width next ready count) :
      ScanContinuations tariff program width s state (count + 1)

private theorem framed_scan_continuations_bound {tariff : Nat → Option FrameTariff}
    {program : Bytes} {width : Nat} {s : StructuralState} {state : ReadMeter} {count : Nat}
    (ran : ScanContinuations tariff program width s state count) (minimum : 520 ≤ width)
    (safe : StructuralState.Valid program.length width s) (resident : PrefixResident s.reader.visited state) :
    count ≤ rank program.length s := by
  induction ran with
  | stop => omega
  | @more s state next ready count step _ ih =>
    have measured := stepFramed_eq_sweep tariff program width s state minimum safe resident
    rw [step] at measured
    cases plain : stepFlat program width s with
    | none => simp only [plain, Bind.bind, Option.bind_none] at measured; contradiction
    | some move =>
      simp only [plain, Bind.bind, Option.bind_some] at measured
      cases funded : through (loadFrame tariff) move.position.visited s.reader.visited state with
      | none => simp only [funded, Option.bind_none] at measured; contradiction
      | some paid =>
        simp only [funded, Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at measured
        obtain ⟨rfl, rfl⟩ := measured.symm
        obtain ⟨prefixVisit, _, _, live, smaller⟩ := stepFlat_valid safe plain
        have visits := through_resident resident prefixVisit funded
        have bound := ih live visits
        omega

theorem initial_scan_continuations_bound (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (meter : ReadMeter) (count : Nat) (minimum : 520 ≤ width)
    (ran : ScanContinuations tariff program width (initialScan program) meter count) :
    count ≤ 74 * program.length + 1 := by
  have bound := framed_scan_continuations_bound ran minimum (initialScan_valid program width)
    (by intro impossible; cases impossible)
  have finish := Bool.toNat_le (decide (0 = program.length))
  simp only [rank, initialScan, Native.scanRank, Nat.sub_zero, List.length_nil, Nat.mul_zero,
    Nat.add_zero] at bound
  change count ≤ program.length * 74 + (decide (0 = program.length)).toNat at bound
  omega

/-- The trailing validation in walk_lookback and walk_layout. Structural
failure suppresses it. Either noninvalid result must finish the sweep. -/
def finishScan (tariff : Nat → Option FrameTariff) (frames : Nat) :
    Option (Wire.PreflightResult × ScanPosition × ReadMeter) → Option (Wire.PreflightResult × ReadMeter)
  | none => none
  | some (tag, pos, state) => (through (loadFrame tariff) frames pos.visited state).map (tag, ·)

/-- For the source-modeled structural path, all frame work is one ordered
sweep from the incoming slot through the last frame. This includes the
suffix after SUCCESS and the trailing operands skipped by layout.
The operand shapes and control guards are those of the patched walker. -/
theorem structural_frame_sweep (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (meter : ReadMeter) (minimum : 520 ≤ width) :
    ∃ flat framed,
      FlatScan program width (initialScan program) flat ∧
      FramedScan tariff program width (initialScan program) meter framed ∧
      finishScan tariff (frameCount program.length width) framed = (do
        let (tag, _) ← flat
        let final ← through (loadFrame tariff) (frameCount program.length width) 0 meter
        pure (tag, final)) := by
  have safe := initialScan_valid program width
  obtain ⟨flat, parsed⟩ := flatScan_total program width (initialScan program) safe
  obtain ⟨framed, actual, result⟩ := parsed.realize tariff meter minimum safe
    (by intro impossible; cases impossible)
  refine ⟨flat, framed, parsed, actual, ?_⟩
  rw [result]
  cases flat with
  | none => rfl
  | some value =>
    obtain ⟨tag, pos⟩ := value
    have bounded := (parsed.bounds safe tag pos rfl).2
    simp only [Bind.bind, Option.bind_some, initialScan]
    rw [through_append (loadFrame tariff) 0 pos.visited (frameCount program.length width)
      meter (Nat.zero_le _) bounded]
    cases through (loadFrame tariff) pos.visited 0 meter with
    | none => rfl
    | some state =>
      simp only [Bind.bind, Option.bind_some, pure, finishScan]
      cases through (loadFrame tariff) (frameCount program.length width) pos.visited state <;> rfl

/-- At this boundary the structural pass has finished all its frame loads.
The execution callback includes its final stack and witness checks. -/
def receiptAfterPreflight (budget : Nat) (cleanup : Bool)
    (execute : ReadMeter → Option ReadMeter) (checked : Option (Wire.PreflightResult × ReadMeter)) :
    Native.Receipt :=
  let final := do
    if !cleanup then none else
      let (tag, state) ← checked
      match tag with
      | .malformed => none
      | .marker => some state
      | .complete => execute state
  match final with
  | none => ⟨false, 0, 0⟩
  | some state => ⟨true, budget - state.work, state.work⟩

/-- The admitted framed path can take its preflight directly from the flat
grammar and a forward meter sweep. It needs the execution callback only
when the structural tag is COMPLETE. The initial work already reflects
indexing, while the public receipt is relative to the original budget. -/
theorem scan_receipt_projection (tariff : Nat → Option FrameTariff) (program : Bytes)
    (width : Nat) (indexed : ReadMeter) (budget : Nat) (cleanup : Bool)
    (execute : ReadMeter → Option ReadMeter) (minimum : 520 ≤ width) :
    ∃ flat scanned,
      FlatScan program width (initialScan program) flat ∧
      FramedScan tariff program width (initialScan program) indexed scanned ∧
      receiptAfterPreflight budget cleanup execute
        (finishScan tariff (frameCount program.length width) scanned) =
      receiptAfterPreflight budget cleanup execute (do
        let (tag, _) ← flat
        let state ← runMeter tariff (frameEvents 0 (frameCount program.length width)) indexed
        pure (tag, state)) := by
  obtain ⟨flat, scanned, grammar, metered, same⟩ :=
    structural_frame_sweep tariff program width indexed minimum
  refine ⟨flat, scanned, grammar, metered, ?_⟩
  rw [same, through_meter, Nat.sub_zero]

end RegScript.CSource.Lookback
