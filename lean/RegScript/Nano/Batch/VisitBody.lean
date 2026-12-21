import RegScript.Nano.Batch.Fold

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open ControlBranch

private def assign (slot : Layout k m) (v : Nat) := slot.link (Product.constant fun i => v.testBit i.val)

private theorem assign_eq (slot : Layout k m) (v : Nat) (f : Frame m) :
    run (assign slot v) f=some (slot.put f (fun i => v.testBit i.val)) := by
  rw [assign,Layout.link_eq,Product.constant_eq];rfl

def zeroAges (p : Ports n m bs cs) (count : Nat) (slots : List (Fin 255)) (f : Frame m) :=
  slots.foldl (fun g i => if i.val<count then (cursorAge p.scratch i).put g (fun _ => false) else g) f

private theorem zeroAges_eq (p : Ports n m bs cs) (count : Nat) (slots : List (Fin 255)) (f : Frame m) :
    run (slots.foldr (fun i r => if i.val<count then (assign (cursorAge p.scratch i) 0).seq r else r) .skip) f=
      some (zeroAges p count slots f) := by
  induction slots generalizing f with
  | nil => rfl
  | cons i is ih =>
    by_cases hot : i.val<count
    · simp only [List.foldr_cons,zeroAges,List.foldl_cons,hot,if_true,run,assign_eq,Nat.zero_testBit,Option.bind_some];exact ih _
    · simp only [List.foldr_cons,zeroAges,List.foldl_cons,hot,if_false];exact ih _

def resetVisit (p : Ports n m bs cs) (count first : Nat) (f : Frame m) :=
  let reset := zeroAges p count (List.finRange 255) f
  let at_ := (byteCursor p.scratch).put reset (fun i => first.testBit i.val)
  let arity := (argumentCount p.scratch).put at_ (fun _ => false)
  (destination p.scratch).put arity (fun _ => false)

def complete (p : Ports n m bs cs) (stopAt : Nat) (f : Frame m) : Bool := decide
  (TapeInvocation.readWord f (byteCursor p.scratch).pin=stopAt ∧
    TapeInvocation.readWord f (argumentCount p.scratch).pin=TapeInvocation.readWord f (destination p.scratch).pin)

private theorem arityFits (p : Ports n m bs cs) (f : Frame m) : TapeInvocation.readWord f (argumentCount p.scratch).pin≤15 := by
  have := (CandidateProbe.bits ((argumentCount p.scratch).get f)).isLt
  change (CandidateProbe.bits ((argumentCount p.scratch).get f)).toNat≤15
  omega

private def donePlan (p : Ports n m bs cs) (stopAt : Nat) :=
  equalWord (byteCursor p.scratch) stopAt (.word (argumentCount p.scratch).pin 15 (fun a =>
    equalWord (destination p.scratch) a TapeWalk.skip TapeWalk.reject)) TapeWalk.reject

private theorem donePlan_eq (p : Ports n m bs cs) (stopAt : Nat) (f : Frame m) (bound : stopAt<2^32) :
    eval (donePlan p stopAt) f=if complete p stopAt f then some f else none := by
  rw [donePlan,equalWord_eq _ _ _ _ _ bound]
  unfold complete
  by_cases pos : TapeInvocation.readWord f (byteCursor p.scratch).pin=stopAt
  · rw [if_pos pos,TapeInvocation.selectWord _ 15 _ _ _ rfl (arityFits p f),equalWord_eq _ _ _ _ _ (by have := arityFits p f;omega)]
    by_cases count : TapeInvocation.readWord f (argumentCount p.scratch).pin=TapeInvocation.readWord f (destination p.scratch).pin
    · rw [if_pos count.symm];simp [pos,count];rfl
    · rw [if_neg (Ne.symm count)];simp [pos,count];rfl
  · rw [if_neg pos];simp [pos];rfl

attribute [local irreducible] stage

/-- The exact per-visit body performs a reset debit, clears the selected
age prefix and starts at the live payload. Its final gate accepts only
when both the byte cursor and the current argument count are complete. -/
theorem visitBody_eq (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (first routines : Nat) (v : BatchFrame.Fields) (f : Frame m)
    (bound : first+1+v.sizeWidth+routines+v.countWidth+v.count+v.size<2^32) :
    let arities := first+1+v.sizeWidth
    let banks := arities+routines+v.countWidth
    let start := banks+v.count
    let finish := start+v.size
    let step := fun off => stage p fee call arities routines banks v.count off finish
    eval (visitBody p fee call first routines v) f =
      (run (fee ((4*v.count+7)/8) 0) f).bind (fun paid =>
        (eval (stages step start v.size) (resetVisit p v.count start paid)).filter (complete p finish)) := by
  let arities := first+1+v.sizeWidth
  let banks := arities+routines+v.countWidth
  let start := banks+v.count
  let finish := start+v.size
  let step := fun off => stage p fee call arities routines banks v.count off finish
  let work := (List.range v.size).map (fun i => step (start+i))
  have order : stages step start v.size=work.foldr Plan.seq TapeWalk.skip := by
    simp only [stages,List.range'_eq_map_range,List.map_map];rfl
  dsimp only
  change ((run (fee _ 0) f).bind (fun paid =>
    (run (((List.finRange 255).foldr (fun i r => if i.val<v.count then (assign (cursorAge p.scratch i) 0).seq r else r) .skip)) paid).bind fun cleared =>
      (run (assign (byteCursor p.scratch) start) cleared).bind fun g =>
        (run (assign (argumentCount p.scratch) 0) g).bind fun h =>
          (run (assign (destination p.scratch) 0) h).bind fun z =>
            (eval (work.foldr Plan.seq TapeWalk.skip) z).bind (fun out => (eval (donePlan p finish) out).bind some)))=_
  rw [←order]
  cases paidResult : run (fee _ 0) f with
  | none => rfl
  | some paid =>
    simp only [Option.bind_some,zeroAges_eq,assign_eq,Nat.zero_testBit]
    change ((eval (stages step start v.size) (resetVisit p v.count start paid)).bind (fun out => (eval (donePlan p finish) out).bind some))=_
    cases runStages : eval (stages step start v.size) (resetVisit p v.count start paid) with
    | none => rfl
    | some out =>
      rw [Option.bind_some,donePlan_eq p finish out bound]
      change (if complete p finish out then some out else none).bind some=if complete p finish out then some out else none
      split <;> rfl

end RegScript.NanoBase.WalkBatch
