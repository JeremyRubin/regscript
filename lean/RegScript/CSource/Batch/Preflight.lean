import RegScript.CSource.Walk.Main
import RegScript.CSource.Batch.Limit
import RegScript.CSource.Batch.Peak
import RegScript.CSourceReleaseScan
import RegScript.CSourceDeclaredPreflight

namespace RegScript.CSource.BatchScratch
open Native Wire
open ReleaseControl (Directory)

private def tagged (d : Directory) (wire : Bytes) (loops : Nat) (r : Reader) :
    Option (Wire.Frame × Nat) := do
  let (h,after) ← Reader.byte? wire r
  let f ← ReleaseHeader.operands d Walk.initial.definition loops h wire after
  return (f.physical (after.unread wire), width f)

private def seen (x : Option (Wire.Frame × Nat)) := x.elim 0 Prod.snd

private theorem tags_read (d : Directory) (wire : Bytes) (loops : Nat) (r : Reader) :
    (tagged d wire loops r).map Prod.fst = ReleaseScan.read d false loops wire r := by
  unfold tagged ReleaseScan.read
  rw [Walk.definition_eq]
  cases Reader.byte? wire r with
  | none => rfl
  | some x =>
    obtain ⟨h,after⟩ := x
    simp only [bind,Option.bind_some]
    cases ReleaseHeader.operands d false loops h wire after <;> rfl

private def amount (d : Directory) (wire : Bytes) (s : Scan.State) :=
  if s.pc = s.limit then 0 else
    match rangeBytes wire s.pc s.limit with
    | [] => 0
    | h::tail => (ReleaseControl.frame d false (Scan.loops s.frames) h tail).elim 0 width

private theorem seen_eq (d : Directory) (wire : Bytes) {c : Step.State Unit} {s : Scan.State}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s) (size : wire.length ≤ 4000000)
    (inside : c.pos ≠ c.limit) : seen (tagged d wire c.loops.toNat (ScanEngine.window c)) = amount d wire s := by
  let r := ScanEngine.window c
  have live := ScanEngine.cursor_le wire rep safe size
  have reader := ScanEngine.window_eq wire c
  rw [rep.pos,rep.limit] at reader
  have ne : s.pc ≠ s.limit := fun eq => inside (UInt64.toNat_inj.mp (rep.pos.trans (eq.trans rep.limit.symm)))
  simp only [amount,ne,if_false,tagged,PolicyRead.byte_step live]
  cases bytes : r.unread wire with
  | nil =>
    rw [←reader,show (ScanEngine.window c).unread wire = [] from bytes]
    rfl
  | cons h tail =>
    have one : 1 ≤ r.len-r.pos := by rw [← Reader.unread_length live,bytes]; simp
    have after : (r.skip 1).unread wire = tail := by rw [Reader.unread_skip,bytes]; rfl
    rw [←reader,show (ScanEngine.window c).unread wire = h::tail from bytes]
    simp only [Walk.definition_eq,List.head?_cons,Option.map_some,bind,Option.bind_some,
      ReleaseHeader.operands_eq d false _ (Reader.skip_live live one) (by decide) h,rep.loops]
    change seen ((ReleaseControl.frame d false _ h ((r.skip 1).unread wire)).bind _) = _
    rw [after]
    cases ReleaseControl.frame d false (Scan.loops s.frames) h tail <;> rfl

/-- The same decoded frame is passed to the native transition and the
max_cursors update. A frame-end step has no instruction operand. -/
def tick (d : Directory) (wire : Bytes) (c : Step.State Unit) :
    Option ((Driver.Status × Step.State Unit) × Nat) :=
  if c.pos = c.limit then ((ScanEngine.step (ReleaseScan.decoder d false) wire c).map (·,0))
  else
    let f := tagged d wire c.loops.toNat (ScanEngine.window c)
    let header := fun (_ : Step.Mode) (s : Step.State Unit) => ScanEngine.transition s (f.map Prod.fst)
    (Step.call ⟨true,false⟩ (Step.withSourceRepeat header) c).map (·,seen f)

private theorem tick_eq (d : Directory) (wire : Bytes) {c : Step.State Unit} {s : Scan.State}
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s) (size : wire.length ≤ 4000000) :
    tick d wire c = (ScanEngine.step (ReleaseScan.decoder d false) wire c).map (·,amount d wire s) := by
  by_cases ended : c.pos = c.limit
  · have atEnd := rep.pos.symm.trans ((congrArg UInt64.toNat ended).trans rep.limit)
    simp [tick,ended,amount,atEnd]
  · simp only [tick,ended,if_false,tags_read,seen_eq d wire rep safe size ended]
    rw [Step.call_header _ _ _ ended,ScanEngine.step,Step.call_header _ _ _ ended]
    rfl

def loop (d : Directory) (wire : Bytes) : Nat → Step.State Unit → Nat → Option (Driver.Status × Nat)
  | 0,_,_ => none
  | fuel+1,c,high => do
    let ((tag,t),n) ← tick d wire c
    let high := BatchPeak.update high n
    if tag = .more then loop d wire fuel t high else return (tag,high)

def countedStep (d : Directory) (wire : Bytes) (s : Step.State Unit × Nat) :
    Option (Driver.Status × Step.State Unit × Nat) := do
  let ((tag,t),n) ← tick d wire s.1
  return (tag,t,BatchPeak.update s.2 n)

/-- Recover the full machine trace of a terminating cursor scan. The
wrapper only observes the final status and the greatest batch width. -/
private theorem trace (d : Directory) (wire : Bytes) (fuel : Nat) {c high tag peak}
    (ran : loop d wire fuel c high = some (tag,peak)) :
    ∃ t, Walk.Returned (countedStep d wire) (c,high) (tag,t,peak) := by
  induction fuel generalizing c high with
  | zero => cases ran
  | succ fuel ih =>
    rw [loop] at ran
    cases next : tick d wire c with
    | none => rw [next] at ran; cases ran
    | some val =>
      obtain ⟨⟨out,t⟩,n⟩ := val
      have act : countedStep d wire (c,high) = some (out,t,max high n) := by
        simp [countedStep,next,BatchPeak.update_eq]
      simp only [next,bind,Option.bind_some,BatchPeak.update_eq] at ran
      cases out with
      | more =>
        obtain ⟨u,path⟩ := ih ran
        exact ⟨u,.again (tag := .more) (Walk.advance_some act) rfl path⟩
      | complete | marker | invalid =>
        all_goals
          simp only [reduceCtorEq,↓reduceIte,pure,Option.some.injEq,Prod.mk.injEq] at ran
          obtain ⟨rfl,rfl⟩ := ran
          exact ⟨t,.stop (Walk.advance_some act) rfl⟩

private theorem restricted_step (d : Directory) (wire : Bytes) (s : Scan.State) (k : Nat)
    (out : Sum PreflightResult Scan.State) (go : (ReleaseScan.grammar d false).step wire s = out)
    (good : out ≠ .inl .malformed) :
    (ReleaseScan.grammar (restricted d k) false).step wire s =
      if amount d wire s ≤ k then out else .inl .malformed := by
  unfold Scan.Grammar.step at go ⊢
  by_cases end_ : s.pc = s.limit
  · simpa only [amount,end_,if_true,Nat.zero_le] using go
  · simp only [amount,end_,if_false] at go ⊢
    cases rd : rangeBytes wire s.pc s.limit with
    | nil => rw [rd] at go; simpa using go
    | cons h tail =>
      rw [rd] at go
      simp only [ReleaseScan.grammar,ReleaseRange.physical] at go ⊢
      obtain ⟨op,got⟩ : ∃ op, ReleaseControl.frame d false (Scan.loops s.frames) h tail = op := ⟨_,rfl⟩
      cases op with
      | none => rw [got] at go; exact False.elim (good go.symm)
      | some f =>
        rw [got] at go
        rw [frameBound d k _ _ _ _ got]
        by_cases fits : width f ≤ k <;> simp [got,fits] at go ⊢ <;> exact go

private theorem simulate (d : Directory) (wire : Bytes) (size : wire.length ≤ 4000000)
    (fuel : Nat) {c : Step.State Unit} {s : Scan.State} {tag : PreflightResult} (high : Nat)
    (rep : ScanStack.Rep c s) (safe : Scan.Valid wire.length s)
    (done_ : (ReleaseScan.grammar d false).run wire fuel s = some tag) :
    ∃ highest,loop d wire fuel c high = some (Driver.scanTag tag,highest) ∧
      (tag = .complete → ∀ k, highest ≤ k ↔ high ≤ k ∧
        (ReleaseScan.grammar (restricted d k) false).result wire s = .complete) := by
  let g := ReleaseScan.grammar d false
  induction fuel generalizing c s high with
  | zero => cases done_
  | succ fuel ih =>
    have native := ScanEngine.step_agrees (ReleaseScan.decoder d false) rep safe size
    unfold ScanEngine.Agrees at native
    change (match g.step wire s with | .inl t => _ | .inr n => _) at native
    rw [Scan.Grammar.run] at done_
    cases act : g.step wire s with
    | inl t =>
      rw [act] at done_ native
      cases done_
      obtain ⟨u,go,_⟩ := native
      refine ⟨max high (amount d wire s),?_,?_⟩
      · cases tag <;> simp [loop,BatchPeak.update_eq,tick_eq d wire rep safe size,go,Driver.scanTag]
      · intro eq k; subst tag
        have sr := (ReleaseScan.grammar (restricted d k) false).step_result wire s safe.window.1 safe.window.2
        rw [restricted_step d wire s k _ act (by simp)] at sr
        by_cases ok : amount d wire s ≤ k <;> simp [ok] at sr <;> simp [←sr,ok,Nat.max_le]
    | inr n =>
      rw [act] at done_ native
      obtain ⟨u,go,relation,_⟩ := native
      obtain ⟨out,ran,meaning⟩ := ih (max high (amount d wire s)) relation (g.valid_next safe act) done_
      refine ⟨out,?_,?_⟩
      · simpa [loop,BatchPeak.update_eq,tick_eq d wire rep safe size,go] using ran
      · intro eq k
        have sr := (ReleaseScan.grammar (restricted d k) false).step_result wire s safe.window.1 safe.window.2
        rw [restricted_step d wire s k _ act (by simp)] at sr
        rw [meaning eq k]
        by_cases ok : amount d wire s ≤ k <;> simp [ok] at sr <;> simp [←sr,ok,Nat.max_le]

/-- A single native scan supplies the source return and maximum BATCH width.
The mark at failure need not be inspected by the allocation wrapper. -/
def preflight (scratch : Driver.Scratch) (d : Directory) : Option (Driver.Status × Nat) :=
  loop d d.main (74*d.main.length+2) (Walk.start d.main scratch ()) 0

private theorem rootResult (d : Directory) (wire : Bytes) :
    (ReleaseScan.grammar d false).result wire (Scan.initial wire) = (ReleaseScan.grammar d false).part 0 0 wire := by
  simp only [Scan.Grammar.result,Scan.initial,rangeBytes,List.drop_zero,Nat.sub_zero,List.take_length]
  change ((ReleaseScan.grammar d false).part 0 0 wire).continueWith .complete = _
  cases (ReleaseScan.grammar d false).part 0 0 wire <;> rfl

private theorem observed (scratch : Driver.Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    ∃ n,preflight scratch d = some (Driver.scanTag ((ReleaseScan.grammar d false).part 0 0 d.main),n) ∧
      ((ReleaseScan.grammar d false).part 0 0 d.main = .complete → ∀ k,
        n ≤ k ↔ (ReleaseScan.grammar (restricted d k) false).part 0 0 d.main = .complete) := by
  have startRep : ScanStack.Rep (Walk.start d.main scratch ()) (Scan.initial d.main) :=
    ScanStack.Rep.start _ _ rfl (UInt64.toNat_ofNat_of_lt' (by change d.main.length < 2^64; omega)) rfl rfl
  obtain ⟨n,ok,limits⟩ := simulate d d.main size _ 0 startRep (Scan.valid_initial d.main)
    ((ReleaseScan.grammar d false).classify_part d.main)
  exact ⟨n,ok,fun e k => by simpa only [Nat.zero_le,true_and,rootResult] using limits e k⟩

theorem preflight_status (scratch : Driver.Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    ∃ n, preflight scratch d = some (DeclaredBody.classify scratch d,n) := by
  obtain ⟨n,h,_⟩ := observed scratch d size
  exact ⟨n,by simpa [DeclaredBody.classify,ScanEngine.classify_eq _ _ _ _ size,ReleaseScan.decoder] using h⟩

theorem preflight_trace (scratch : Driver.Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    ∃ n t, preflight scratch d = some (DeclaredBody.classify scratch d,n) ∧
      Walk.Returned (countedStep d d.main) (Walk.start d.main scratch (),0)
        (DeclaredBody.classify scratch d,t,n) := by
  obtain ⟨n,h⟩ := preflight_status scratch d size
  obtain ⟨t,path⟩ := trace d d.main _ h
  exact ⟨n,t,h,path⟩

theorem preflight_eq (scratch : Driver.Scratch) (d : Directory) (code : List ReleaseControl.Instr)
    (size : d.main.length ≤ 4000000) (parsed : ReleaseControl.scan d false d.main = .code code) :
    preflight scratch d = some (.complete,peak code) := by
  have neutral (s : PreflightResult) : ReleaseRange.observed false s = s := by cases s <;> rfl
  have finished := ReleaseScan.root_part d false d.main
  rw [neutral,parsed] at finished
  change (ReleaseScan.grammar d false).part 0 0 d.main = .complete at finished
  obtain ⟨n,actual,caps⟩ := observed scratch d size
  have both (k : Nat) : n ≤ k ↔ peak code ≤ k := by
    have eq := ReleaseRange.scanFuel_eq (restricted d k) false d.main.length 0 0 d.main
    rw [neutral] at eq
    have lim := rangeBound d k d.main.length 0 ⟨0,0⟩ d.main [] code parsed
    simp only [peak,Nat.zero_le,true_and] at lim
    rw [caps finished k]
    change ReleaseRange.scanFuel (restricted d k) false d.main.length 0 0 d.main = .complete ↔ _
    rw [eq,←lim]
    cases ReleaseControl.scanBytes (restricted d k) false d.main.length ⟨0,0⟩ d.main <;> decide
  have same := Nat.le_antisymm ((both _).mpr (Nat.le_refl _)) ((both _).mp (Nat.le_refl _))
  simpa [finished,same,Driver.scanTag] using actual

theorem returned_peak {scratch : Driver.Scratch} {d : Directory} {code : List ReleaseControl.Instr}
    {tag n} (size : d.main.length ≤ 4000000) (parsed : ReleaseControl.scan d false d.main = .code code)
    (ran : preflight scratch d = some (tag,n)) : n = peak code :=
  (Prod.mk.inj (Option.some.inj (ran.symm.trans (preflight_eq _ _ _ size parsed)))).2

end RegScript.CSource.BatchScratch
