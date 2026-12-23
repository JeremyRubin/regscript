import RegScript.ReleaseMachine

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSegments
open ReleaseMachine VM

/-- Consume exactly the bytes belonging to the segment selectors.
The program cursor at each step is the ordinary release cursor. -/
def readParts (ord : Option Nat) : Nat → List Bytes → Op (List Bytes)
  | 0, parts => pure parts
  | n+1, parts => do
    let sel ← codeByte
    let added ← appendSegment ord parts sel
    readParts ord n added

private theorem fold_eq (ord : Option Nat) (ix : List Nat) (parts : List Bytes) :
    ix.foldlM (m:=Op) (fun prior _ => do let sel ← codeByte; appendSegment ord prior sel) parts=
      readParts ord ix.length parts := by
  induction ix generalizing parts with
  | nil => rfl
  | cons _ tail ih =>
    rw [List.foldlM_cons,List.length_cons,readParts]
    simp only [ih,bind_assoc]

theorem segmentList_read (ord : Option Nat) (count : Nat) : segmentList ord count=(do
    guard (count≤64)
    debit (units count)
    let parts ← readParts ord count []
    debit (units parts.length)
    return parts) := by
  simp only [ReleaseMachine.segmentList,fold_eq,List.length_range]

theorem segments_read (ord : Option Nat) : segments ord=(do
    let count := (← codeByte).toNat
    guard (count≤64)
    debit (units count)
    let parts ← readParts ord count []
    debit (units parts.length)
    return parts) := by
  simp only [ReleaseMachine.segments,segmentList_read]


theorem single_eq (ord : Option Nat) (ps : List Bytes) (sel : UInt8) (st : State)
    (single : ¬(128≤sel.toNat ∧ sel.toNat<192)) : appendSegment ord ps sel st=
      if ps.length<64 then (source ord sel st).map (fun q => (ps++[q.1],q.2)) else none := by
  by_cases fit : ps.length<64
  · simp only [appendSegment,if_neg single,guard,if_pos fit,pure_bind]
    change ((source ord sel st).bind fun q => some (ps++[q.1],q.2))=_
    cases source ord sel st <;>rfl
  · simp only [appendSegment,if_neg single,guard,if_neg fit];rfl

theorem multi_eq (ord : Option Nat) (ps : List Bytes) (sel : UInt8) (st : State)
    (plural : 128≤sel.toNat ∧ sel.toNat<192) : appendSegment ord ps sel st=st.banks[0]?.bind fun v =>
      let n := sel.toNat-127
      if n≤v.values.length ∧ ps.length+n≤64 then some (ps++v.values.drop (v.values.length-n),
        {st with banks:=st.banks.set 0 {v with values:=v.values.take (v.values.length-n)}}) else none := by
  simp only [appendSegment,if_pos plural,bind,StateT.bind]
  cases seen : st.banks[0]? with
  | none => simp [bank,seen]
  | some v =>
    have has : bank 0 st=some (v,st) := by simp [bank,seen]
    rw [has,Option.bind_some,Option.bind_some]
    split <;> rename_i valid
    · simp only [guard,if_pos valid];rfl
    · simp only [guard,if_neg valid];rfl

private theorem addedLength (ord : Option Nat) (ps : List Bytes) (sel : UInt8) (st : State)
    (qs : List Bytes) (t : State) (got : appendSegment ord ps sel st=some (qs,t)) : ps.flatten.length≤qs.flatten.length := by
  by_cases plural : 128≤sel.toNat ∧ sel.toNat<192
  · rw [multi_eq ord ps sel st plural] at got
    obtain ⟨v,_,result⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at result
    split at result
    · cases result;simp
    · contradiction
  · rw [single_eq ord ps sel st plural] at got
    split at got
    · obtain ⟨q,_,eq⟩ := Option.map_eq_some_iff.mp got
      cases eq;simp
    · contradiction

theorem readLength (ord : Option Nat) (count : Nat) (ps : List Bytes) (st : State)
    (qs : List Bytes) (t : State) (got : readParts ord count ps st=some (qs,t)) : ps.flatten.length≤qs.flatten.length := by
  induction count generalizing ps st with
  | zero => change some (ps,st)=_ at got;cases got;exact Nat.le_refl _
  | succ k ih =>
    change ((codeByte st).bind fun p => (appendSegment ord ps p.1 p.2).bind fun q => readParts ord k q.1 q.2)=_ at got
    rcases Option.bind_eq_some_iff.mp got with ⟨p,_,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨q,op,result⟩
    exact Nat.le_trans (addedLength ord ps p.1 p.2 q.1 q.2 op) (ih q.1 q.2 result)

def bounded (ord : Option Nat) (cap count : Nat) (ps : List Bytes) (st : State) : Option (List Bytes × State) := do
  let (out,t) ← readParts ord count ps st
  guard (out.flatten.length≤cap)
  return (out,t)

theorem bounded_step (ord : Option Nat) (cap count : Nat) (ps : List Bytes) (st : State) :
    bounded ord cap (count+1) ps st=(codeByte st).bind fun p => (appendSegment ord ps p.1 p.2).bind fun q =>
      if q.1.flatten.length≤cap then bounded ord cap count q.1 q.2 else none := by
  unfold bounded
  change ((((codeByte st).bind fun p => (appendSegment ord ps p.1 p.2).bind fun q => readParts ord count q.1 q.2)).bind _)=_
  rw [Option.bind_assoc]
  apply congrArg (Option.bind (codeByte st))
  funext p
  rw [Option.bind_assoc]
  apply congrArg (Option.bind (appendSegment ord ps p.1 p.2))
  funext q
  by_cases ok : q.1.flatten.length≤cap
  · rw [if_pos ok];rfl
  · rw [if_neg ok]
    cases got : readParts ord count q.1 q.2 with
    | none => rfl
    | some pair =>
      have length := readLength ord count q.1 q.2 pair.1 pair.2 got
      rcases pair with ⟨out,t⟩
      change q.1.flatten.length≤out.flatten.length at length
      simp only [Option.bind_some,guard,if_neg (show ¬out.flatten.length≤cap by omega)];rfl

end RegScript.NanoBase.WalkSegments
