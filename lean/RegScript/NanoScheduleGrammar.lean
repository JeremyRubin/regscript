import RegScript.NanoScheduleToken

namespace RegScript.NanoBase.ScheduleGrammar
open ReleaseBatch ScheduleToken

inductive Event where
  | routine (id : Nat)
  | arg (a : Arg)
deriving DecidableEq, Repr

def event (bs : Bytes) (tag : Tag) : Event :=
  if tag.argument then
    let source := bs.headD 0
    let data := bs.drop 1
    let v := UlebWidth.number (data.take tag.fieldWidth)
    if source=0 then .arg (.literal ((data.drop tag.fieldWidth).take v))
    else .arg (.fromBank (source.toNat-1) v)
  else .routine (UlebWidth.number (bs.take tag.fieldWidth))

def add : Event → (List Arg × List Call) → List Arg × List Call
  | .arg a, (as,cs) => (a::as,cs)
  | .routine id, (as,cs) => ([],⟨id,as⟩::cs)

private def args (count : Nat) : Nat → Bytes → Option (List Arg × Bytes)
  | 0, bs => some ([],bs)
  | k+1, bs => do
    let (a,t) ← readArg count bs
    let (as,t) ← args count k t
    return (a::as,t)

private def call (as : Bytes) (count : Nat) (bs : Bytes) := do
  let (id,tail) ← u32 bs
  let arity ← as[id]?
  let (xs,t) ← args count arity.toNat tail
  return (Call.mk id xs,t)

private theorem call_eq (as : Bytes) (count : Nat) (bs : Bytes) : call as count bs = record as count bs := by
  simp only [call,record]
  congr 1
  funext p; rcases p with ⟨id,wire⟩; dsimp only; congr 1
  funext a; congr 1
  generalize a.toNat = k
  induction k generalizing wire with
  | zero => rfl
  | succ k ih =>
    rw [args]
    congr 1
    funext pair; rcases pair with ⟨a,r⟩; dsimp only; congr 1
    exact ih _

private theorem drop_suffix {t bs : Bytes} (h : t <:+ bs) : bs.drop (bs.length-t.length) = t := by
  obtain ⟨p,rfl⟩ := h; simp

private theorem arg_suffix (count : Nat) (bs t : Bytes) (a : Arg) (h : readArg count bs=some (a,t)) :
    t <:+ bs := by
  cases bs with
  | nil => contradiction
  | cons b bs =>
    unfold readArg at h
    by_cases src : b.toNat≤count
    · simp only [src,guard,if_true,pure,bind,Option.bind_some] at h
      cases hs : u32 bs with
      | none => simp [hs] at h
      | some pair =>
        obtain ⟨v,r⟩ := pair
        have suff := (u32_suffix hs).trans (List.suffix_cons b bs)
        by_cases z : b=0
        · simp only [hs,Option.bind_some,z,if_true] at h
          change ((if v≤520 then some () else none).bind fun _ =>
            (if v≤r.length then some (r.take v,r.drop v) else none).bind
              fun p => some (Arg.literal p.1,p.2)) = some (a,t) at h
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq]
          split at h <;> simp_all only [Option.bind_none,Option.bind_some,reduceCtorEq,Option.some.injEq,Prod.mk.injEq]
          obtain ⟨_,rfl⟩ := h
          exact (List.drop_suffix _ _).trans suff
        · simp [hs,z] at h; obtain ⟨_,rfl⟩ := h; exact suff
    · simp [src,guard,failure] at h

private theorem args_suffix (count k : Nat) (bs t : Bytes) (as : List Arg) (ok : args count k bs=some (as,t)) :
    t <:+ bs := by
  induction k generalizing bs t as with
  | zero => cases ok; simp
  | succ k ih =>
    simp only [args,bind,Option.bind_eq_some_iff,Prod.exists] at ok
    obtain ⟨a,r,one,xs,rest,more,_,rfl⟩ := ok
    exact (ih r _ xs more).trans (arg_suffix count bs r a one)

private theorem call_short (as : Bytes) (c : Nat) (bs t : Bytes) (x : Call) (h : call as c bs=some (x,t)) :
    t.length<bs.length := by
  simp only [call,bind,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨id,r,hs,b,_,xs,r',doneArgs,_,rfl⟩ := h
  have hi := (UlebWidth.width_eq hs).2.1
  have lo := (args_suffix _ _ _ _ _ doneArgs).length_le
  omega

private theorem fuel (as : Bytes) (count : Nat) (bs : Bytes) (k j : Nat) (hk : bs.length≤k) (hj : bs.length≤j) :
    records as count k bs = records as count j bs := by
  induction k generalizing bs j with
  | zero => have e := List.eq_nil_of_length_eq_zero (by omega : bs.length=0); subst bs; cases j <;> rfl
  | succ k ih =>
    cases bs with
    | nil => cases j <;> rfl
    | cons b bs =>
      cases j with
      | zero => simp at hj
      | succ j =>
        simp only [records,← call_eq]
        cases h : call as count (b::bs) with
        | none => rfl
        | some p =>
          obtain ⟨x,t⟩ := p
          have ht := call_short _ _ _ _ _ h
          simp only [List.length_cons] at *
          simp only [bind,Option.bind_some,ih t j (by omega) (by omega)]

def result (as : Bytes) (count : Nat) (bs : Bytes) (left : UInt8) := do
  let (xs,t) ← args count left.toNat bs
  let cs ← records as count t.length t
  return (xs,cs)

theorem empty (as : Bytes) (count : Nat) (left : UInt8) :
    result as count [] left = if left.toNat=0 then some ([],[]) else none := by
  unfold result
  cases left.toNat <;> rfl

theorem start (as : Bytes) (count : Nat) (bs : Bytes) :
    (result as count bs 0).map Prod.snd = records as count bs.length bs := by
  simp only [result,UInt8.toNat_zero,args,bind,pure,Option.bind_some]
  cases records as count bs.length bs <;> rfl

private def span (n : Nat) (bs : Bytes) := if n≤bs.length then some (bs.take n,bs.drop n) else none

private def arg (count : Nat) (b : UInt8) (bs : Bytes) := do
  guard (b.toNat≤count)
  let (v,r) ← u32 bs
  if b=0 then
    guard (v≤520)
    let (xs,t) ← span v r
    return (Arg.literal xs,t)
  return (Arg.fromBank (b.toNat-1) v,r)

/-- The release grammar at a nonempty cursor consumes exactly the edge
and token emitted at that cursor, including the implicit argument list
selected by the current routine's arity. -/
theorem cons (as : Bytes) (count : Nat) (b : UInt8) (bs : Bytes) (left : UInt8) :
    result as count (b::bs) left =
      (edge as count left.toNat (b::bs)).bind (fun e =>
        (result as count ((b::bs).drop e.used) e.remaining.toUInt8).map (add (event (b::bs) e.tag))) := by
  by_cases fresh : left.toNat=0
  · unfold result edge parseWith
    simp only [fresh,if_true,args,bind,pure,Option.bind_some,List.length_cons,records,← call_eq,call]
    cases hs : u32 (b::bs) with
    | none => rfl
    | some p =>
      obtain ⟨id,r⟩ := p
      simp only [Option.bind_some]
      cases har : as[id]? with
      | none => rfl
      | some ar =>
        have drop := drop_suffix (u32_suffix hs)
        have ⟨number,used,_⟩ := UlebWidth.width_eq hs
        simp only [Option.bind_some,recEdge,UInt8.toNat_ofNat_of_lt' ar.toNat_lt,drop,event,Bool.false_eq_true,if_false,number]
        cases ha : args count ar.toNat r with
        | none => rfl
        | some p =>
          obtain ⟨xs,t⟩ := p
          have le := (args_suffix _ _ _ _ _ ha).length_le
          simp only [List.length_cons] at used
          simp only [Option.bind_some]
          rw [fuel as count t bs.length t.length (by omega) (Nat.le_refl _)]
          cases hrec : records as count t.length t <;> simp [add]
  · have rem := left.toNat_lt
    have succ : left.toNat=(left.toNat-1)+1 := by omega
    have small : left.toNat-1<256 := by omega
    unfold result edge parseWith
    conv => lhs; rw [succ,args]
    simp only [fresh,if_false]
    rw [show readArg count (b::bs) = arg count b bs from rfl]
    unfold arg
    by_cases src : b.toNat≤count
    · simp only [src,guard,if_true,pure,bind,Option.bind_some]
      cases hs : u32 bs with
      | none => rfl
      | some p =>
        obtain ⟨v,r⟩ := p
        have drop := drop_suffix (u32_suffix hs)
        have number := (UlebWidth.width_eq hs).1
        have splitDrop (k : Nat) : (b::bs).drop (1+(bs.length-r.length)+k) = r.drop k := by
          rw [← List.drop_drop,Nat.add_comm 1,List.drop_succ_cons,drop]
        by_cases z : b=0
        · subst b
          by_cases limit : v≤520 <;> by_cases fits : v≤r.length
          all_goals simp only [if_true,limit,fits,span,true_and,Option.bind_some,
            argEdge,splitDrop,event,List.headD_cons,List.drop_succ_cons,List.drop_zero,number,drop,
            UInt8.toNat_ofNat',Nat.mod_eq_of_lt small] <;> try rfl
          cases args count (left.toNat-1) (r.drop v) with
          | none => rfl
          | some p => obtain ⟨xs,t⟩ := p; cases hr : records as count t.length t <;> simp [hr,add]
        · simp only [z,if_false,if_true,Option.bind_some,argEdge,splitDrop,event,List.headD_cons,List.drop_succ_cons,List.drop_zero,
            number,UInt8.toNat_ofNat',Nat.mod_eq_of_lt small]
          cases args count (left.toNat-1) r with
          | none => rfl
          | some p => obtain ⟨xs,t⟩ := p; cases hr : records as count t.length t <;> simp [hr,add]
    · simp [src,guard,failure]

private theorem counts (as bs : Bytes) (left : UInt8) (c d : Nat)
    (same : ∀ x : UInt8, x.toNat≤c ↔ x.toNat≤d) : result as c bs left = result as d bs left := by
  cases bs with
  | nil => simp [empty]
  | cons b bs =>
    rw [cons,cons]
    have e : edge as c left.toNat (b::bs) = edge as d left.toNat (b::bs) := by simp only [edge,parseWith,same]
    rw [e]
    cases h : edge as d left.toNat (b::bs) with
    | none => rfl
    | some e =>
      have short := (ScheduleToken.bounds _ _ _ _ _ h).1
      simp only [Option.bind_some]
      rw [counts as ((b::bs).drop e.used) e.remaining.toUInt8 c d same]
termination_by bs.length
decreasing_by simp; omega

theorem saturated (as bs : Bytes) (c : Nat) :
    records as (min 255 c).toUInt8.toNat bs.length bs = records as c bs.length bs := by
  rw [← start,← start,counts _ _ _ _ c]
  intro x
  have small := x.toNat_lt
  simp only [UInt8.toNat_ofNat_of_lt' (by omega : min 255 c < 256)]
  omega

end RegScript.NanoBase.ScheduleGrammar
