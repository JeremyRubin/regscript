import RegScript.CSource.Frame.Branch
import RegScript.CSource.Frame.Repeat
import RegScript.CSource.Header.Control
import RegScript.CSource.Walk.Main
import RegScript.CSourceReaderCore
import RegScript.CSourceScanStack
import RegScript.CSourcePasses

namespace RegScript.CSource.ScanEngine
open Native Wire Driver Step

/-- A header decoder is local to a live physical cursor. Frame progress,
scratch safety and the do/while execution are proved below, once for every
framing grammar with the stated single-header interpretation. -/
structure Decoder where
  grammar : Scan.Grammar
  read : Nat → Bytes → Reader → Option Frame
  read_eq : ∀ d {r : Reader} {wire : Bytes} {max : Nat}, r.Live wire max → max < 2^32 →
    read d wire r = match r.unread wire with | [] => none | h::tail => grammar.read d h tail
  bounded_body : ∀ {n h tail count body rest},
    grammar.read n h tail = some (.loop count body rest) → body.length < 256

variable (decoder : Decoder)

def window (s : Step.State μ) : Reader :=
  ⟨⟨some 0, s.limit.toNat⟩, s.pos.toNat⟩

def enter (s : Step.State μ) (pc limit : Nat)
    (f : Execute.FrameEnd.FrameWords) (loop : Bool) : Option (Status × Step.State μ) := do
  let i ← wordIndex 36 s.depth
  return (.complete, ScanStack.push s i f pc.toUInt64 limit.toUInt64 loop)

/-- The scan never reads or writes the ordinal slot. Pass an unknown
slot to the helper and use the returned frame and reader limit. -/
def enterRepeat (s : Step.State μ) (pc : Nat) (count : UInt8) (len : Nat) :
    Option (Status × Step.State μ) := do
  let (frame,cells) ← FrameRepeat.call ⟨pc.toUInt64,count,len.toUInt8,true⟩
    ⟨s.limit,s.ordinal,s.inLoop,none⟩
  enter s pc cells.limit.toNat frame true

theorem enterRepeat_eq (s : Step.State μ) (pc : Nat) (count : UInt8) (len : Nat)
    (short : len < 256) (fits : pc + len < 2^32) :
    enterRepeat s pc count len = enter s pc (pc + len)
      ⟨s.limit.toUInt32,(pc + len).toUInt32,s.ordinal,len.toUInt8,1⟩ true := by
  rw [enterRepeat, FrameRepeat.scan _ _ _ _ short fits]
  simp only [bind, Option.bind_some, UInt64.toNat_ofNat_of_lt' (show pc + len < 2^64 by omega)]

def enterIf (s : Step.State μ) (pc yes no : Nat) : Option (Status × Step.State μ) := do
  let first ← FrameBranch.IR.scan FrameBranch.code
  let (frame,start,limit) ← FrameBranch.IR.install FrameBranch.code s.limit
    pc.toUInt64 yes.toUInt64 no.toUInt64 first
  let i ← wordIndex 36 s.depth
  return (.complete, ScanStack.push s i frame start limit false)

theorem enterIf_eq (s : Step.State μ) (pc yes no : Nat) :
    enterIf s pc yes no = enter s pc (pc+yes).toUInt32.toNat
      ⟨s.limit.toUInt32,(pc+yes+no).toUInt32,0,0,0⟩ false := by
  have stop : ((pc+yes).toUInt32.toNat + no).toUInt32 = (pc+yes+no).toUInt32 := by
    apply UInt32.toNat_inj.mp
    simp <;> omega
  have widen (x : UInt32) : x.toNat.toUInt64 = x.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp
  simp only [enterIf, enter, FrameBranch.code_eq, FrameBranch.IR.scan_first,
    FrameBranch.IR.install_eq, bind, Option.bind_some, pure, if_true, stop, widen]

/-- Observe the reader and live frames at the next header. On a terminal
return the caller can observe the status and VM payload, and its local
reader is discarded. Decoding immutable operands before testing depth
gives the same rejection as the C short circuit when the stack is full. -/
def transition (s : Step.State μ) (f : Option Frame) : Option (Status × Step.State μ) :=
  match f with
  | none => some (.invalid, s)
  | some .success => some (.marker, s)
  | some (.op args _) => some (.complete, {s with pos := s.pos + (1 + args.length).toUInt64})
  | some (.loop count body _) =>
    if s.loops.toNat ≥ HeaderControl.loop.limit then some (.invalid, s)
    else enterRepeat s (s.pos.toNat + 3) count body.length
  | some (.branch _ width yes no _) =>
    if (s.depth - s.loops).toNat ≥ HeaderControl.branch.limit then some (.invalid, s)
    else enterIf s (s.pos.toNat + width) yes.length no.length

def header (wire : Bytes) (_mode : Mode) (s : Step.State μ) : Option (Status × Step.State μ) :=
  transition s (decoder.read s.loops.toNat wire (window s))

def step (wire : Bytes) (s : Step.State μ) :=
  Step.call ⟨true, false⟩ (withSourceRepeat (header decoder wire)) s

theorem window_eq (wire : Bytes) (s : Step.State μ) :
    (window s).unread wire = rangeBytes wire s.pos.toNat s.limit.toNat := by simp [Reader.unread, window, rangeBytes]

theorem cursor_le (wire : Bytes) {c : Step.State μ} {s : Scan.State}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s) (size : wire.length ≤ 4000000) :
    (window c).Live wire 4000000 := by
  have h := safe.window
  refine ⟨?_, ?_, ?_, by simp [window]⟩ <;>
    dsimp [window] <;> first | simpa [rep.pos, rep.limit] using h.1 |
      simpa [rep.limit] using h.2 | simpa [rep.limit] using Nat.le_trans h.2 size

/-- The one-step contract includes successful operand reading even on branches
the executor will later skip. No mutation of the VM payload is visible. -/
def Agrees (wire : Bytes) (c : Step.State μ) (s : Scan.State) : Prop :=
  match decoder.grammar.step wire s with
  | .inl tag => ∃ t, step decoder wire c = some (scanTag tag, t) ∧ t.payload = c.payload
  | .inr next => ∃ t, step decoder wire c = some (.more, t) ∧ ScanStack.Rep t next ∧ t.payload = c.payload

private theorem enter_rep {c : Step.State μ} {s : Scan.State} (rep : ScanStack.Rep c s)
    (f : Execute.FrameEnd.FrameWords) (loop : Bool) (lives : f.visits = if loop then 1 else 0)
    (pc hi : Nat) (room : s.frames.length < 36) (p : pc < 2^64) (bound : hi < 2^64) :
    ∃ t, enter c pc hi f loop = some (.complete, t) ∧ t.payload = c.payload ∧
      ScanStack.Rep t ⟨pc, hi, ⟨loop, f.resume.toNat, f.parentEnd.toNat⟩ :: s.frames⟩ := by
  let i : Fin 36 := ⟨s.frames.length, room⟩
  have index : wordIndex 36 c.depth = some i := by simp [wordIndex, rep.depth, i, room]
  refine ⟨ScanStack.push c i f pc.toUInt64 hi.toUInt64 loop, by simp [enter, index], rfl, ?_⟩
  have grown := rep.push i f pc.toUInt64 hi.toUInt64 loop (by rfl) lives
  simpa only [UInt64.toNat_ofNat_of_lt' p, UInt64.toNat_ofNat_of_lt' bound] using grown

theorem step_inside {wire : Bytes} {c : Step.State μ} {s : Scan.State}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s)
    (size : wire.length ≤ 4000000) (inside : c.pos ≠ c.limit) : Agrees decoder wire c s := by
  have hp := safe.window.1
  have hl := safe.window.2
  have hif := safe.2.2.1
  have hloop := safe.2.2.2
  have counts := Scan.count_depth s.frames
  have ne : s.pc ≠ s.limit := by
    intro eq
    exact inside (UInt64.toNat_inj.mp (rep.pos.trans (eq.trans rep.limit.symm)))
  have raw := decoder.read_eq c.loops.toNat (cursor_le wire rep safe size) (by decide)
  rw [window_eq, rep.pos, rep.limit, rep.loops] at raw
  have len : (rangeBytes wire s.pc s.limit).length = s.limit - s.pc := by
    simp [rangeBytes, Nat.min_eq_left (show s.limit - s.pc ≤ wire.length - s.pc by omega)]
  unfold Agrees
  rw [Scan.Grammar.step, if_neg ne]
  have ctl := Step.call_header ⟨true, false⟩ (withSourceRepeat (header decoder wire)) c inside
  change step decoder wire c = ((header decoder wire ⟨true, false⟩ c).map _) at ctl
  rw [header, rep.loops, raw] at ctl
  unfold transition at ctl
  simp only [HeaderControl.loop_limit, HeaderControl.branch_limit,
    enterIf_eq] at ctl
  cases windowBytes : rangeBytes wire s.pc s.limit with
  | nil => simp [windowBytes] at len; omega
  | cons h tail =>
    rw [windowBytes] at ctl len
    dsimp only at ctl
    simp only [List.length_cons] at len
    dsimp only
    cases parsed : decoder.grammar.read (Scan.loops s.frames) h tail with
    | none =>
      simp only [parsed, Option.map_some] at ctl
      exact ⟨_, ctl, rfl⟩
    | some fr =>
      rw [parsed] at ctl
      have parts := decoder.grammar.parts _ h tail fr parsed
      cases fr with
      | success => exact ⟨_, ctl, rfl⟩
      | op args rest =>
        change tail = args ++ rest at parts
        have lenses := congrArg List.length parts
        simp only [List.length_append] at lenses
        have small : c.pos.toNat + (1 + args.length) < 2^64 := by rw [rep.pos]; omega
        have wadd : (c.pos + (1 + args.length).toUInt64).toNat = s.pc + 1 + args.length := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by change 1 + args.length < 2^64; omega), Nat.mod_eq_of_lt small, rep.pos]
          omega
        refine ⟨_, ctl, ?_, rfl⟩
        simpa only [wadd] using rep.advance (c.pos + (1 + args.length).toUInt64)
      | loop count body rest =>
        obtain ⟨pre, plen, part⟩ := parts
        have n := congrArg List.length part
        simp only [List.length_append, plen] at n
        by_cases full : Scan.loops s.frames ≥ 4
        · simp only [full, if_true]
          refine ⟨c, ?_, rfl⟩
          simpa [rep.loops, full, scanTag] using ctl
        · simp only [full, if_false]
          have room : s.frames.length < 36 := by omega
          let stop := c.pos.toNat + 3 + body.length
          have small : stop < 2^32 := by dsimp [stop]; rw [rep.pos]; omega
          simp only [enterRepeat_eq c _ _ _ (decoder.bounded_body parsed) small] at ctl
          have lim : c.limit.toNat < 2^32 := by rw [rep.limit]; omega
          let f : Execute.FrameEnd.FrameWords := ⟨c.limit.toUInt32, stop.toUInt32, c.ordinal, body.length.toUInt8, 1⟩
          obtain ⟨t, entered, payload, next⟩ := enter_rep rep f true rfl (c.pos.toNat + 3) stop room
            (by rw [rep.pos]; omega) (by omega)
          dsimp only [f, stop] at entered
          refine ⟨t, ?_, ?_, payload⟩
          · simpa only [rep.loops, full, if_false, entered, Option.map_some, ↓reduceIte] using ctl
          · change ScanStack.Rep t ⟨_, stop, ⟨true, stop.toUInt32.toNat, c.limit.toUInt32.toNat⟩ :: _⟩ at next
            rw [UInt32.toNat_ofNat_of_lt' small, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt lim] at next
            simpa only [stop, rep.limit, rep.pos] using next
      | branch cond width yes no rest =>
        obtain ⟨pre, plen, part⟩ := parts
        have n := congrArg List.length part
        simp only [List.length_append] at n
        have nloops : c.loops ≤ c.depth := by rw [UInt32.le_iff_toNat_le, rep.loops, rep.depth]; omega
        have depth : (c.depth - c.loops).toNat = Scan.ifs s.frames := by
          rw [UInt32.toNat_sub_of_le _ _ nloops, rep.depth, rep.loops]; omega
        by_cases full : Scan.ifs s.frames ≥ 32
        · simp only [full, if_true]
          refine ⟨c, ?_, rfl⟩
          simpa [depth, full, scanTag] using ctl
        · simp only [full, if_false]
          let pc := c.pos.toNat + width
          let mid := pc + yes.length
          let stop := mid + no.length
          have small : stop < 2^32 := by dsimp [stop, mid, pc]; rw [rep.pos]; omega
          have mid32 : mid < 2^32 := by dsimp [stop] at small; omega
          have hi : mid < 2^64 := by dsimp [stop] at small; omega
          have hp' : pc < 2^64 := by dsimp [mid] at hi; omega
          have lim : c.limit.toNat < 2^32 := by rw [rep.limit]; omega
          let f : Execute.FrameEnd.FrameWords := ⟨c.limit.toUInt32, stop.toUInt32, 0, 0, 0⟩
          obtain ⟨t, entered, payload, next⟩ := enter_rep rep f false rfl pc mid (by omega) hp' hi
          dsimp only [f, stop, mid, pc] at entered
          dsimp only [mid, pc] at mid32
          refine ⟨t, ?_, ?_, payload⟩
          · simpa only [depth, full, if_false, UInt32.toNat_ofNat_of_lt' mid32, entered,
              Option.map_some, ↓reduceIte] using ctl
          · change ScanStack.Rep t ⟨pc, mid, ⟨false, stop.toUInt32.toNat, c.limit.toUInt32.toNat⟩ :: _⟩ at next
            rw [UInt32.toNat_ofNat_of_lt' small, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt lim] at next
            simpa only [stop, mid, pc, rep.limit, rep.pos] using next


theorem step_agrees {wire : Bytes} {c : Step.State μ} {s : Scan.State}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s)
    (size : wire.length ≤ 4000000) : Agrees decoder wire c s := by
  by_cases endOfRange : c.pos = c.limit
  · have ended := ScanStack.step_end wire (header decoder wire) rep endOfRange safe.2.2.2
    have limit : s.pc = s.limit := rep.pos.symm.trans ((congrArg UInt64.toNat endOfRange).trans rep.limit)
    have same : decoder.grammar.step wire s = Scan.step wire s := by
      simp only [Scan.Grammar.step, Scan.step, limit, if_true]
      cases s.frames <;> rfl
    unfold Agrees
    rw [same]
    cases h : Scan.step wire s <;> rw [h] at ended <;> exact ended
  · exact step_inside decoder rep safe size endOfRange

/-- Distinguish exhausted proof fuel or a failed memory access from the
ordinary INVALID result returned on malformed bytecode. -/
def run (wire : Bytes) : Nat → Step.State μ → Option (Status × Step.State μ)
  | 0, _ => none
  | fuel + 1, s => do
    let (tag, next) ← step decoder wire s
    if tag = .more then run wire fuel next else return (tag, next)

private theorem run_simulates {wire : Bytes} (size : wire.length ≤ 4000000)
    (fuel : Nat) {c : Step.State μ} {s : Scan.State} {tag : PreflightResult}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s)
    (finished : decoder.grammar.run wire fuel s = some tag) :
    ∃ t, run decoder wire fuel c = some (scanTag tag, t) ∧ t.payload = c.payload := by
  induction fuel generalizing s c with
  | zero => cases finished
  | succ fuel ih =>
    have same := step_agrees decoder rep safe size
    unfold Agrees at same
    rw [Scan.Grammar.run] at finished
    cases hs : decoder.grammar.step wire s with
    | inl result =>
      rw [hs] at finished same
      cases finished
      obtain ⟨u, act, payload⟩ := same
      refine ⟨u, ?_, payload⟩
      cases tag <;> simp [run, act, scanTag]
    | inr next =>
      rw [hs] at finished same
      obtain ⟨u, act, relation, payload⟩ := same
      obtain ⟨t, ended, keep⟩ := ih relation (decoder.grammar.valid_next safe hs) finished
      exact ⟨t, by simp [run, act, ended], keep.trans payload⟩

/-- Every reachable source scan finishes, including malformed input. The
executable bound is derived from the physical number of bytes and frame
depth. It imposes no additional instruction or nesting limit. -/
theorem run_eq (wire : Bytes) (scratch : Driver.Scratch) (m : μ) (size : wire.length ≤ 4000000) :
    ∃ t, run decoder wire (74 * wire.length + 2) (Walk.start wire scratch m) =
      some (scanTag (decoder.grammar.part 0 0 wire), t) ∧ t.payload = m := by
  exact run_simulates decoder size _ (ScanStack.Rep.start _ _ rfl
    (UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega)) rfl rfl)
    (Scan.valid_initial wire) (decoder.grammar.classify_part wire)

/-- Terminal tag and unchanged VM payload observed by the caller. -/
def classify (wire : Bytes) (scratch : Driver.Scratch) (m : μ) : Status × μ :=
  match run decoder wire (74 * wire.length + 2) (Walk.start wire scratch m) with
  | some (tag, t) => (tag, t.payload)
  | none => (.invalid, m)

theorem classify_eq (wire : Bytes) (scratch : Driver.Scratch) (m : μ)
    (size : wire.length ≤ 4000000) :
    classify decoder wire scratch m = (scanTag (decoder.grammar.part 0 0 wire), m) := by
  refine (run_eq decoder wire scratch m size).elim fun t h => ?_
  unfold classify
  rw [h.1]
  exact congrArg (Prod.mk _) h.2

/-- Every finite scan that returns a tag realizes the unbounded C loop
with the same final state. No missing step can witness INVALID. -/
private theorem calls_of_run (wire : Bytes) (fuel : Nat) {c : Step.State μ} {final}
    (ended : run decoder wire fuel c = some final) :
    Walk.Returned (step decoder wire) c final := by
  induction fuel generalizing c with
  | zero => cases ended
  | succ fuel ih =>
    rw [run] at ended
    cases e : step decoder wire c with
    | none => rw [e] at ended; cases ended
    | some out =>
      obtain ⟨tag, t⟩ := out
      rw [e] at ended
      cases tag with
      | more => exact .again (tag := .more) (Walk.advance_some e) rfl (ih ended)
      | invalid | marker | complete =>
        all_goals
          simp only [bind, Option.bind_some, reduceCtorEq, ↓reduceIte, pure, Option.some.injEq] at ended
          subst final
          exact .stop (Walk.advance_some e) rfl

theorem callsWalk (wire : Bytes) (scratch : Driver.Scratch) (m : μ) (size : wire.length ≤ 4000000) :
    ∃ t, Walk.Returned (step decoder wire) (Walk.start wire scratch m)
      (scanTag (decoder.grammar.part 0 0 wire), t) ∧ t.payload = m := by
  obtain ⟨t, ran, keep⟩ := run_eq decoder wire scratch m size
  exact ⟨t, calls_of_run decoder wire _ ran, keep⟩

end RegScript.CSource.ScanEngine
