import RegScript.Nano.Control.TapeStep
import RegScript.Nano.Control.RangePath

namespace RegScript.NanoBase.TapeRefinement
open ReleaseControl ProgramTokens ControlBranch TapeWalk

abbrev Ordinals m := List (Ordinal m)
abbrev Relation m σ := Ordinals m → List Nat → Frame m → σ → Prop

private def test (e : Effects σ) (ords : List Nat) (cond : UInt8) (s : σ) := do
  let (v,t) ← e.source ords cond s
  return (← ValueTest.choose cond v,t)

private def charged (e : Effects σ) (s : σ) := (e.debit 1 s).map e.dispatch

def Ordered (p : Pins n m) (refs : Ordinals m) : Prop :=
  ∀ j,j<refs.length → ∃ room : j<RoutineDepth.repeatLimit,refs.reverse[j]?=some (.index (p.loopIndex ⟨j,room⟩))

theorem Ordered.push (h : Ordered p refs) (room : refs.length<RoutineDepth.repeatLimit) :
    Ordered p (.index (p.loopIndex ⟨refs.length,room⟩)::refs) := by
  intro j fit
  simp only [List.length_cons] at fit
  rw [List.reverse_cons]
  by_cases old : j<refs.length
  · rw [List.getElem?_append_left (by simpa using old)];exact h j old
  · have eq : j=refs.length := by omega
    subst j
    rw [List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
    exact ⟨room,rfl⟩

/-- The cursor and ordinal are freshly written by seek before each
dispatch. A returned loop body can leave its own values in these pins. -/
structure Positioned (p : Pins n m) (origin pc len : Nat) (ords : List Nat) (f : Frame m) : Prop where
  base : p.origin.get f=fun i => origin.testBit i.val
  cursor : p.position.get f=fun i => pc.testBit i.val
  endPos : p.endPos.get f=fun i => (pc+len).testBit i.val
  ordinal : (if f p.ordinalPresent then some (CandidateProbe.bits (p.ordinal.get f)).toNat else none)=ords.head?

/-- Primitive effects relate caller-owned physical state to a release
state. Loop slots are indexed by their live depth and remain disjoint
from the ordinary state and from their parents. -/
structure EffectsAt (p : Pins n m) (a : Arms m) (defs mode : Bool) (rd : Reader) (origin : Nat)
    (call : Call m) (e : Effects σ) (invoke : Invoke σ) (rel : Relation m σ) (allow : AtomPath.Permit) : Prop where
  safe : ∀ pc len l, (rd pc len l).fits len
  loaded : ∀ refs ords f s, rel refs ords f s → (TapeStep.table p defs).get f=ProgramFrame.inputFrame n rd mode
  length : ∀ refs ords f s, rel refs ords f s → refs.length=ords.length
  seek : ∀ refs ords f s, rel refs ords f s → ∀ pc len,
    ∃ g, eval (TapeWalk.seek p origin pc len refs) f=some g ∧ rel refs ords g s ∧ Positioned p origin pc len ords g
  dispatch : ∀ refs ords f s, rel refs ords f s → ∀ pc len, Positioned p origin pc len ords f →
    Option.Rel (fun g t => rel refs ords g t ∧ Positioned p origin pc len ords g) (eval a.dispatch f) (charged e s)
  debit : ∀ refs ords f s, rel refs ords f s → ∀ pc len last w, rd pc len refs.length=.loop last w →
    Option.Rel (rel refs ords) (eval (a.repeatDebit ((w+7)/8)) f) (e.debit ((w+7)/8) s)
  atom : ∀ refs ords f s, rel refs ords f s → ∀ pc len w op ifs,
    refs.length≤RoutineDepth.repeatLimit ∧ ifs≤RoutineDepth.conditionalLimit →
    origin≤pc → (defs=false → Ordered p refs) → allow ords pc op →
    Positioned p origin pc len ords f → rd pc len refs.length=.atom w op →
    Option.Rel (rel refs ords) (eval (TapeWalk.atom p a defs call pc w refs ifs) f) (runAtom e invoke ords ifs pc s op)
  condition : ∀ refs ords f s, rel refs ords f s → ∀ pc len c h y z,
    Positioned p origin pc len ords f → rd pc len refs.length=.branch c h y z →
    Option.Rel (fun g (v : Bool × σ) => rel refs ords g v.2 ∧ g p.condition=v.1)
      (run (a.loadCondition (pc+1)) f) (test e ords c s)
  count : ∀ refs ords f s, rel refs ords f s → ∀ pc len last w, rd pc len refs.length=.loop last w →
    CandidateProbe.octet f (p.bytes (pc+1))=last
  keep : ∀ refs ords f s (room : refs.length<RoutineDepth.repeatLimit) v, rel refs ords f s →
    rel refs ords ((p.loopIndex ⟨refs.length,room⟩).put f (LoopOrdinal.encode v)) s
  enter : ∀ refs ords f s (room : refs.length<RoutineDepth.repeatLimit) i, i<256 →
    let slot := p.loopIndex ⟨refs.length,room⟩
    rel refs ords f s ∧ slot.get f=LoopOrdinal.encode i →
      rel (.index slot::refs) (i::ords) f s
  leave : ∀ refs ords f s (room : refs.length<RoutineDepth.repeatLimit) i,
    let slot := p.loopIndex ⟨refs.length,room⟩
    rel (.index slot::refs) (i::ords) f s →
      rel refs ords f s ∧ slot.get f=LoopOrdinal.encode i

private abbrev Rec (σ : Type) := Nat → Nat → List Nat → Nat → σ → Option σ

private def next (e : Effects σ) (invoke : Invoke σ) (step : Rec σ)
    (pc len : Nat) (os : List Nat) (ifs : Nat) (s : σ) : Token → Option σ
  | .invalid | .marker => none
  | .atom w op => (runAtom e invoke os ifs pc s op).bind (step (pc+w) (len-w) os ifs)
  | .loop last w =>
    if os.length<RoutineDepth.repeatLimit ∧ 0<w then do
      let t ← e.debit ((w+7)/8) s
      let u ← (List.range (last.toNat+1)).foldlM (fun t i => step (pc+3) w (i::os) ifs t) t
      step (pc+3+w) (len-3-w) os ifs u
    else none
  | .branch cond h y z =>
    if ifs<RoutineDepth.conditionalLimit then do
      let (yes,t) ← test e os cond s
      let u ← if yes then step (pc+h) y os (ifs+1) t else step (pc+h+y) z os (ifs+1) t
      step (pc+h+y+z) (len-h-y-z) os ifs u
    else none

private def step (rd : Reader) (e : Effects σ) (call : Invoke σ) (fuel : Nat) : Rec σ :=
  fun pc len os ifs s => TokenWalk.execute rd e call fuel pc len ⟨os.length,ifs⟩ os ifs s

private theorem step_eq (rd : Reader) (e : Effects σ) (call : Invoke σ) (fuel pc len : Nat) (os : List Nat) (ifs : Nat) (s : σ) :
    step rd e call (fuel+1) pc (len+1) os ifs s = (charged e s).bind
      (fun t => next e call (step rd e call fuel) pc (len+1) os ifs t (rd pc (len+1) os.length)) := by
  simp only [step,TokenWalk.execute,charged,bind,Option.bind_map]
  cases d : e.debit 1 s with
  | none => rfl
  | some t =>
    simp only [Option.bind_some,Function.comp_apply]
    cases tok : rd pc (len+1) os.length with
    | invalid | marker => rfl
    | atom w op => simp only [next,TokenWalk.atom_eq]; rfl
    | loop last w =>
      by_cases ok : os.length<RoutineDepth.repeatLimit ∧ 0<w <;> simp [next,guard,ok,failure,step]
    | branch c h y z =>
      by_cases ok : ifs<RoutineDepth.conditionalLimit
      · simp only [next,ok,if_true,guard,pure,bind,Option.bind_some,test,Option.bind_assoc]
        cases src : e.source os c (e.dispatch t) with
        | none => rfl
        | some pair => obtain ⟨line,u⟩ := pair; cases q : ValueTest.choose c line <;> simp [q,step]
      · simp [next,guard,ok,failure]

private theorem changeRel {a : Option α} {b : Option β} (r : α → β → Prop) (r' : α → β → Prop)
    (h : Option.Rel r a b) (map : ∀ x y, r x y → r' x y) : Option.Rel r' a b := by
  cases h with | none => exact .none | some h => exact .some (map _ _ h)

private theorem noResult (x : Option α) : x.bind (fun _ => (none : Option β)) = none := by cases x <;> rfl

private theorem first (p : Plan m) (tail : List (Plan m)) (f : Frame m) :
    eval (series (p::tail)) f=(eval p f).bind (eval (series tail)) := rfl

private theorem last (p : Plan m) (f : Frame m) : eval (series [p]) f=eval p f := by
  change (eval p f).bind some=_
  simp

private theorem single (body : Body m) (f : Frame m) : eval (Plan.action body) f=run body f := rfl

/-- All structural execution is derived by induction on the raw cursor
walk. Only single machine transitions are premises of this theorem. -/
theorem interval (p : Pins n m) (a : Arms m) (defs mode : Bool) (rd : Reader) (origin : Nat)
    (call : Call m) (e : Effects σ) (invoke : Invoke σ) (rel : Relation m σ)
    (v : EffectsAt p a defs mode rd origin call e invoke rel allow)
    (fuel pc len : Nat) (refs : Ordinals m) (os : List Nat) (ifs : Nat) (f : Frame m) (s : σ)
    (room : pc+len≤n) (deep : refs.length≤RoutineDepth.repeatLimit) (branches : ifs≤RoutineDepth.conditionalLimit) (start : rel refs os f s)
    (floor : origin≤pc) (ordered : defs=false → Ordered p refs) (code : List Instr)
    (scan : ProgramTokens.range rd mode fuel pc len ⟨os.length,ifs⟩ []=.code code) (scope : AtomPath.Covers allow os code) :
    Option.Rel (rel refs os) (eval (TapeWalk.range p a defs call fuel origin pc len refs ifs) f)
      (step rd e invoke fuel pc len os ifs s) := by
  induction fuel generalizing pc len refs os ifs f s code with
  | zero =>
    cases len with
    | zero => obtain ⟨g,ran,h,_⟩ := v.seek _ _ _ _ start pc 0; simp only [TapeWalk.range,if_true,ran]; exact .some h
    | succ k => exact .none
  | succ fuel ih =>
    cases len with
    | zero =>
      obtain ⟨g,ran,h,_⟩ := v.seek _ _ _ _ start pc 0
      simp only [TapeWalk.range,if_neg (Nat.not_lt_of_ge room),if_true,ran]
      exact .some h
    | succ k =>
      obtain ⟨g,ran,hg,cursor⟩ := v.seek _ _ _ _ start pc (k+1)
      have loaded u (h : eval (TapeWalk.seek p origin pc (k+1) refs) f=some u) :
          (TapeStep.table p defs).get u=ProgramFrame.inputFrame n rd mode := by
        rw [ran] at h; cases h; exact v.loaded _ _ g s hg
      have lengths := v.length _ _ _ _ start
      simp only [TapeWalk.range,if_neg (Nat.not_lt_of_ge room),if_neg (Nat.succ_ne_zero k)]
      rw [TapeStep.one_eq _ _ _ _ _ _ _ _ _ _ _ _ _ room deep v.safe loaded,
        ran,Option.bind_some,step_eq,←lengths]
      have size := v.safe pc (k+1) refs.length
      have decoded {t} (hit : rd pc (k+1) refs.length=t) : rd pc (k+1) os.length=t := by rw [←lengths];exact hit
      cases tok : rd pc (k+1) refs.length with
      | invalid | marker =>
        simp only [TapeStep.decoded,next,noResult]
        exact .none
      | atom w op =>
        obtain ⟨tail,tailOk,rfl⟩ := AtomPath.atom scan (decoded tok)
        rw [tok] at size; change 0<w ∧ w≤k+1 at size
        rw [TapeStep.decoded,first]
        apply LoopOrdinal.bind (v.dispatch _ _ _ _ hg _ _ cursor)
        intro u t rep
        rw [first,next]
        apply LoopOrdinal.bind (v.atom _ _ _ _ rep.1 _ _ _ _ _ ⟨deep,branches⟩ floor ordered scope.here rep.2 tok)
        intro out t' good
        rw [last]
        exact ih _ _ _ _ _ _ _ (by omega) deep branches good (by omega) ordered tail tailOk scope.tail
      | branch c h y z =>
        obtain ⟨yes,no,tail,leftOk,rightOk,tailOk,rfl⟩ := AtomPath.branch scan (decoded tok)
        rw [tok] at size; change 0<h ∧ h+y+z≤k+1 at size
        by_cases cap : ifs<RoutineDepth.conditionalLimit
        · rw [TapeStep.decoded,if_neg (by omega),first]
          apply LoopOrdinal.bind (v.dispatch _ _ _ _ hg _ _ cursor)
          intro u t rep
          rw [first,Arms.condition_eq,next,if_pos cap]
          apply LoopOrdinal.bind (v.condition _ _ _ _ rep.1 _ _ _ _ _ _ rep.2 tok)
          intro u' pair condition
          obtain ⟨b,t'⟩ := pair
          simp only [first,eval,condition.2,bind]
          cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> apply LoopOrdinal.bind
          · exact ih _ _ _ _ _ _ _ (by omega) deep (by omega) condition.1 (by omega) ordered no rightOk scope.right
          · intro out final good;rw [last]
            exact ih _ _ _ _ _ _ _ (by omega) deep branches good (by omega) ordered tail tailOk scope.tail
          · exact ih _ _ _ _ _ _ _ (by omega) deep (by omega) condition.1 (by omega) ordered yes leftOk scope.left
          · intro out final good;rw [last]
            exact ih _ _ _ _ _ _ _ (by omega) deep branches good (by omega) ordered tail tailOk scope.tail
        · simp [TapeStep.decoded,next,cap,Nat.le_of_not_gt cap,reject,eval,run]
      | loop lastByte w =>
        obtain ⟨body,tail,bodyOk,tailOk,rfl⟩ := AtomPath.loop scan (decoded tok)
        rw [tok] at size; change 3+w≤k+1 at size
        by_cases cap : refs.length<RoutineDepth.repeatLimit
        · by_cases positive : 0<w
          · rw [TapeStep.decoded,dif_pos cap,if_neg (by omega),first]
            apply LoopOrdinal.bind (v.dispatch _ _ _ _ hg _ _ cursor)
            intro u t rep
            rw [first,next,if_pos (And.intro (lengths ▸ cap) positive)]
            apply LoopOrdinal.bind (v.debit _ _ _ _ rep.1 _ _ _ _ tok)
            intro u' t' rep'
            let slot := p.loopIndex ⟨refs.length,cap⟩
            let cleared := slot.put u' (LoopOrdinal.encode 0)
            have clear : run (setWord slot 0) u'=some cleared := by rw [setWord,Layout.link_eq,Product.constant_eq];rfl
            rw [first,single,clear,Option.bind_some,first]
            have saved : rel refs os cleared t' := v.keep _ _ _ _ cap _ rep'
            have counted := LoopOrdinal.counted_eq (p.bytes (pc+1)) slot
              (TapeWalk.range p a defs call fuel origin (pc+3) w (.index slot::refs) ifs)
              (fun i t => step rd e invoke fuel (pc+3) w (i::os) ifs t)
              (rel refs os) cleared t' (lastByte.toNat+1) (by rw [v.count _ _ _ _ saved _ _ _ _ tok]) saved
              (Layout.get_put ..) (fun g t b h => v.keep _ _ _ _ cap b h) (by
                intro i pos fNow tNow active ordinal
                have inner := v.enter _ _ _ _ cap i (by have := lastByte.toNat_lt; omega) ⟨active,ordinal⟩
                exact changeRel _ _ (ih _ _ _ _ _ _ _ (by omega) (by simp; omega) branches inner
                  (by omega) (fun same => (ordered same).push cap) body bodyOk (scope.loop i))
                  (fun _ _ hit => v.leave _ _ _ _ cap i hit))
            rw [correct] at counted
            apply LoopOrdinal.bind counted
            intro out final good
            rw [last];exact ih _ _ _ _ _ _ _ (by omega) deep branches good.1 (by omega) ordered tail tailOk scope.tail
          · have w0 : w=0 := by omega
            simp [TapeStep.decoded,next,cap,w0,reject,eval,run]
        · have no : ¬os.length<RoutineDepth.repeatLimit := by omega
          simp [TapeStep.decoded,next,cap,no,reject,eval,run]

theorem release (p : Pins n m) (a : Arms m) (defs mode : Bool) (rd : Reader) (origin : Nat)
    (call : Call m) (e : Effects σ) (invoke : Invoke σ) (rel : Relation m σ)
    (v : EffectsAt p a defs mode rd origin call e invoke rel allow) (fuel pc len : Nat)
    (refs : Ordinals m) (os : List Nat) (ifs : Nat) (f : Frame m) (s : σ)
    (room : pc+len≤n) (deep : refs.length≤RoutineDepth.repeatLimit) (branches : ifs≤RoutineDepth.conditionalLimit) (start : rel refs os f s)
    (code : List Instr) (admitted : ProgramTokens.range rd mode fuel pc len ⟨os.length,ifs⟩ []=.code code)
    (floor : origin≤pc) (ordered : defs=false → Ordered p refs) (scope : AtomPath.Covers allow os code) :
    Option.Rel (rel refs os) (run (lower (TapeWalk.range p a defs call fuel origin pc len refs ifs)) f)
      (execList e invoke os ifs s code) := by
  rw [correct,←TokenWalk.execute_eq _ _ _ _ _ _ _ _ _ admitted]
  exact interval p a defs mode rd origin call e invoke rel v fuel pc len refs os ifs f s room deep branches start floor ordered code admitted scope

end RegScript.NanoBase.TapeRefinement
