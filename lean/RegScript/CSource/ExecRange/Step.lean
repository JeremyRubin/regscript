import RegScript.CSource.ExecRange.Dispatch
import RegScript.CSource.Walk.RepeatSlots

namespace RegScript.CSource.ReleaseExecHeader
open Driver
open ExecuteControl (enterBranch enterRepeat)
open ReleaseControl (Frame Directory Invoke Effects Bytes)
open ReleaseReplay (Action)

private def gather (read : Nat → Option UInt8) (base : Nat) (outer : List Nat) :
    Nat → Option (List Nat)
  | 0 => some outer
  | n+1 => do
    let previous ← gather read base outer n
    let o ← read (base+n)
    return o.toNat :: previous

private def ordinalAt (s : Step.State σ) (i : Nat) :=
  if h : i < 4 then s.slots.ordinals ⟨i,h⟩ else none

/-- Callees inherit caller ordinals logically. Their freshly allocated
scratch can contain arbitrary data in every slot below that baseline. -/
def activeOrds (outer : List Nat) (s : Step.State σ) : Option (List Nat) := do
  guard (outer.length ≤ s.loops.toNat)
  gather (ordinalAt s) outer.length outer (s.loops.toNat-outer.length)

theorem activeOrds_inherited (outer : List Nat) (s : Step.State σ) (same : s.loops.toNat = outer.length) :
    activeOrds outer s = some outer := by
  simp [activeOrds, same, guard, gather]

private theorem gather_agrees (r q : Nat → Option UInt8) (base : Nat) (outer : List Nat)
    (n : Nat) (eq : ∀ i, base ≤ i → i < base+n → r i = q i) :
    gather r base outer n = gather q base outer n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gather, ih (fun i h b => eq i h (by omega)), eq (base+n) (by omega) (by omega)]

/-- A child range may overwrite all its own inactive entries. The active
caller prefix of both scratch arrays remains byte-for-byte unchanged. -/
def ScratchPrefix (a b : Step.State σ) : Prop :=
  (∀ i : Fin 36, i.val < a.depth.toNat → b.slots.frames i = a.slots.frames i) ∧
  (∀ i : Fin 4, i.val < a.loops.toNat → b.slots.ordinals i = a.slots.ordinals i)

theorem activeOrds_agree (outer : List Nat) {a b : Step.State σ}
    (same : a.loops = b.loops) (saved : ScratchPrefix a b) :
    activeOrds outer b = activeOrds outer a := by
  unfold activeOrds
  rw [←same]
  congr 1; funext _
  apply gather_agrees
  intro i lo hi
  by_cases valid : i < 4
  · have below : i < a.loops.toNat := by omega
    simpa [ordinalAt, valid] using saved.2 ⟨i,valid⟩ below
  · simp [ordinalAt, valid]

/-- Extending the local loop stack reads just its new ordinal slot and
retains the caller's logical suffix, including inherited callee ordinals. -/
theorem activeOrds_push (outer : List Nat) {a b : Step.State σ} {ords : List Nat}
    (old : activeOrds outer a = some ords) (saved : ScratchPrefix a b)
    (grow : b.loops.toNat = a.loops.toNat+1) (j : Fin 4) (atSlot : j.val = a.loops.toNat)
    (v : UInt8) (written : b.slots.ordinals j = some v) :
    activeOrds outer b = some (v.toNat :: ords) := by
  have le : outer.length ≤ a.loops.toNat := by
    by_cases h : outer.length ≤ a.loops.toNat
    · exact h
    · simp [activeOrds, guard, failure, h] at old
  have bound : a.loops.toNat < 4 := atSlot ▸ j.isLt
  have address : ordinalAt b a.loops.toNat = some v := by
    simp [ordinalAt, ←atSlot, written]
  simp [activeOrds, guard, le] at old
  have prior : gather (ordinalAt b) outer.length outer (a.loops.toNat-outer.length) = some ords := by
    rw [←old]
    apply gather_agrees
    intro i lo hi
    have below : i < a.loops.toNat := by omega
    have valid : i < 4 := by omega
    simpa [ordinalAt, valid] using saved.2 ⟨i,valid⟩ below
  have newSize : a.loops.toNat+1-outer.length = (a.loops.toNat-outer.length)+1 := by omega
  simp [activeOrds, guard, grow, show outer.length ≤ a.loops.toNat+1 by omega, newSize,
    gather, prior, Nat.add_sub_of_le le, address]

private theorem gather_at (read : Nat → Option UInt8) (n : Nat) (ords : List Nat)
    (good : gather read 0 [] n = some ords) :
    ords.length = n ∧ ∀ i, i < n → ∃ v, read i = some v ∧ ords.reverse[i]? = some v.toNat := by
  induction n generalizing ords with
  | zero => cases good; simp
  | succ n ih =>
    cases prev : gather read 0 [] n with
    | none => simp [gather, prev] at good
    | some prevs =>
      obtain ⟨sz,earlier⟩ := ih prevs prev
      cases current : read n with
      | none => simp [gather,prev,current] at good
      | some v =>
        simp [gather,prev,current] at good
        subst ords
        refine ⟨by simp [sz],?_⟩
        intro i h
        by_cases last : i = n
        · subst i
          exact ⟨v,current,by simp [sz]⟩
        · obtain ⟨u,readAt,entry⟩ := earlier i (by omega)
          exact ⟨u,readAt,by rw [List.reverse_cons,List.getElem?_append_left (by simp [sz]; omega)]; exact entry⟩

/-- Source SIGSITE borrows this array directly from the main executor.
The logical innermost-first order reverses the physical slot numbering. -/
theorem activeOrds_main_slot {s : Step.State σ} {ords : List Nat} (ok : activeOrds [] s = some ords)
    (i : Fin 4) (live : i.val < s.loops.toNat) :
    ∃ v, s.slots.ordinals i = some v ∧ ords.reverse[i.val]? = some v.toNat := by
  simp [activeOrds,guard] at ok
  obtain ⟨v,cell,at_⟩ := (gather_at _ _ _ ok).2 i.val live
  exact ⟨v,by simpa [ordinalAt] using cell,at_⟩

private theorem gather_from (read : Nat → Option UInt8) (xs : List Nat)
    (cells : ∀ i v, xs.reverse[i]? = some v → read i = some v.toUInt8 ∧ v < 256) :
    gather read 0 [] xs.length = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have low (i v : Nat) (hit : xs.reverse[i]? = some v) :
        read i = some v.toUInt8 ∧ v < 256 := by
      have bound := (List.getElem?_eq_some_iff.mp hit).choose
      exact cells i v (by rw [List.reverse_cons,List.getElem?_append_left bound]; exact hit)
    have top := cells xs.length x (by simp)
    simp [gather, ih low, top.1, Nat.mod_eq_of_lt top.2]

/-- Realize any byte-valued ordinal list by its defined cells alone. -/
theorem activeOrds_of_slots (s : Step.State σ) (xs : List Nat) (len : s.loops.toNat = xs.length)
    (depth : xs.length ≤ 4)
    (cells : ∀ (j : Fin 4) v, xs.reverse[j.val]? = some v →
      s.slots.ordinals j = some v.toUInt8 ∧ v < 256) :
    activeOrds [] s = some xs := by
  simp only [activeOrds, List.length_nil, Nat.zero_le, guard, if_true, pure, bind, Option.bind_some,
    Nat.sub_zero,len]
  apply gather_from
  intro i v hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  simp only [List.length_reverse] at bound
  have h : i < 4 := by omega
  simpa [ordinalAt,h] using cells ⟨i,h⟩ v hit

/-- Frame entry on the real finite slot arrays, in the 64-bit current ABI.
Positions and frame lengths use the C field widths. An atom advances over
its header and every consumed operand in the original physical range. -/
def materialize (s : Step.State σ) (tail : Bytes) (f : Frame) (a : Action σ) :
    Option (Step.State σ) :=
  match f, a with
  | .special _ rest, .atom u =>
    some {s with payload := u, pos := s.pos + (1+tail.length-rest.length).toUInt64}
  | .ordinary (.op args _), .atom u =>
    some {s with payload := u, pos := s.pos + (1+args.length).toUInt64}
  | .ordinary (.branch _ width yes no _), .branch truth u => do
    guard ((s.depth-s.loops).toNat < HeaderControl.branch.limit)
    enterBranch {s with payload := u} (s.pos.toNat+width) yes.length no.length truth
  | .ordinary (.loop count body _), .loop u => do
    guard (s.loops.toNat < HeaderControl.loop.limit)
    enterRepeat {s with payload := u} (s.pos.toNat+3) count body.length.toUInt8
  | _,_ => none

private theorem push_prefix (s : Step.State σ) (u : σ) (i : Fin 36)
    (index : i.val = s.depth.toNat) (f : Native.Execute.FrameEnd.FrameWords)
    (pc lim : UInt64) (loop : Bool) :
    ScratchPrefix s (ScanStack.push {s with payload := u} i f pc lim loop) := by
  constructor
  · intro j below
    have diff : j ≠ i := by intro eq; subst j; omega
    simp [ScanStack.push, diff]
  · intro j _; rfl

private theorem index_val {n : Nat} {x : UInt32} {i : Fin n} (ok : Step.wordIndex n x = some i) :
    i.val = x.toNat := by
  unfold Step.wordIndex at ok
  split at ok <;> cases ok; rfl

theorem materialize_prefix (s : Step.State σ) (tail : Bytes) (f : Frame) (a : Action σ)
    {t : Step.State σ} (got : materialize s tail f a = some t) : ScratchPrefix s t := by
  cases f with
  | special atom rest =>
    cases a <;> simp [materialize] at got
    subst t; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | ordinary f =>
    cases f with
    | success => cases a <;> contradiction
    | op args rest =>
      cases a <;> simp [materialize] at got
      subst t; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | branch cond width yes no rest =>
      cases a with
      | atom | loop => contradiction
      | branch truth u =>
        by_cases room : (s.depth-s.loops).toNat < 32
        · cases h : Step.wordIndex 36 s.depth with
          | none => simp [materialize, guard, HeaderControl.branch_limit, room, enterBranch, h] at got
          | some i =>
            simp only [materialize, guard, HeaderControl.branch_limit, room, if_true, bind, pure,
              Option.bind_some, enterBranch, h, FrameBranch.code_eq, FrameBranch.IR.install_eq,
              Option.some.injEq] at got
            subst t; exact push_prefix s u i (index_val h) _ _ _ _
        · simp [materialize, guard, HeaderControl.branch_limit, room, failure] at got
    | loop count body rest =>
      cases a with
      | atom | branch => contradiction
      | loop u =>
        by_cases room : s.loops.toNat < 4
        · cases h : Step.wordIndex 36 s.depth with
          | none => simp [materialize, guard, HeaderControl.loop_limit, room, enterRepeat, h] at got
          | some i =>
            cases k : Step.wordIndex 4 s.loops with
            | none => simp [materialize, guard, HeaderControl.loop_limit, room, enterRepeat, h, k] at got
            | some j =>
              simp only [materialize, guard, HeaderControl.loop_limit, room, if_true, bind, pure,
                Option.bind_some, enterRepeat, h, k, FrameRepeat.active, Option.some.injEq] at got
              subst t
              constructor
              · intro o below
                have diff : o ≠ i := by have := index_val h; intro eq; subst o; omega
                simp [ScanStack.push, diff]
              · intro o old
                have diff : o ≠ j := by have := index_val k; intro eq; subst o; omega
                simp [diff]
        · simp [materialize, guard, HeaderControl.loop_limit, room, failure] at got

/-- Execution is reached only after structural preflight has excluded early
SUCCESS. Its local state on INVALID is discarded. The caller can pass an
arbitrary inactive prefix to handle a routine definition. -/
def header (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (outer : List Nat) (wire : Bytes) (s : Step.State σ) : Option (Status × Step.State σ) := do
  let ords ← activeOrds outer s
  let r := ScanEngine.window s
  match observe e call d definition s.loops.toNat ords (s.depth-s.loops).toNat wire r s.payload with
  | none => return (.invalid,s)
  | some (f,a) =>
    match materialize s ((r.unread wire).drop 1) f a with
    | none => return (.invalid,s)
    | some t => return (.complete,t)

def stepWith (read : Step.State σ → Option (Status × Step.State σ)) :=
  Step.call ⟨false,false⟩ (Step.withSourceRepeat (fun _ => read))

def step (e : Effects σ) (call : Invoke σ) (d : Directory) (definition : Bool)
    (outer : List Nat) (wire : Bytes) :=
  stepWith (header e call d definition outer wire)

theorem step_header (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Bool)
    (outer : List Nat) (wire : Bytes) (s : Step.State σ) (inside : s.pos ≠ s.limit) :
    step e call d defn outer wire s =
      (header e call d defn outer wire s).map (fun (out,t) => (if out = .complete then .more else out,t)) :=
  Step.call_header _ _ _ inside

/-- A physical header in the walked range makes the parser's transition.
INVALID exposes the status alone. Successful calls carry the actual
borrowed slots, machine state and physical post-header cursor. -/
theorem step_on_header (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Bool)
    (outer ords : List Nat) (wire : Bytes) (s : Step.State σ) (inside : s.pos ≠ s.limit)
    (active : activeOrds outer s = some ords) {max : Nat}
    (live : (ScanEngine.window s).Live wire max) (narrow : max < 2^32)
    (h : UInt8) (tail : Bytes) (bytes : (ScanEngine.window s).unread wire = h :: tail) :
    step e call d defn outer wire s =
      match (do
        let f ← ReleaseControl.frame d defn s.loops.toNat h tail
        let a ← ReleaseReplay.enter e call ords (s.depth-s.loops).toNat s.pos.toNat h s.payload f
        materialize s tail f a) with
      | none => some (.invalid,s)
      | some t => some (.more,t) := by
  rw [step_header _ _ _ _ _ _ _ inside]
  simp only [header, active, bind, Option.bind_some]
  rw [observe_eq _ _ _ _ _ _ _ _ _ _ live narrow, bytes]
  simp only [List.drop_succ_cons, List.drop_zero]
  simp only [ScanEngine.window, bind]
  cases decoded : ReleaseControl.frame d defn s.loops.toNat h tail with
  | none => rfl
  | some f =>
    cases action : ReleaseReplay.enter e call ords (s.depth-s.loops).toNat s.pos.toNat h s.payload f with
    | none => simp [action, pure]
    | some a => cases m : materialize s tail f a <;> simp [action, m, pure]

end RegScript.CSource.ReleaseExecHeader
