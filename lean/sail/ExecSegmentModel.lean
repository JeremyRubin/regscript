import SourceRead

/-! Expand a scanned list of selectors. A plural selector removes a
  suffix from bank zero in one operation. Later selectors see the
  shortened bank, while the result retains the removed values in order. -/
namespace RegScript.RV64.SailProof.SegmentOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseMachine

def append (file : Register → Bytes) (ord : Option Nat) (banks : List Bank)
    (parts : List Bytes) (sel : UInt8) : Option (List Bytes × List Bank) :=
  if 128 ≤ sel.toNat ∧ sel.toNat < 192 then
    let n := sel.toNat - 127
    match banks with
    | [] => none
    | b::bs =>
      if n ≤ b.values.length ∧ parts.length + n ≤ 64 then
        let offset := b.values.length - n
        some (parts ++ b.values.drop offset, {b with values := b.values.take offset}::bs)
      else none
  else if parts.length < 64 then
    (SourceOp.value file banks ord sel).map fun xs => (parts ++ [xs], banks)
  else none

def collect (file : Register → Bytes) (ord : Option Nat) :
    Bytes → List Bytes → List Bank → Option (List Bytes × List Bank)
  | [], parts, banks => some (parts, banks)
  | sel::tags, parts, banks =>
    (append file ord banks parts sel).bind fun (next, live) => collect file ord tags next live

/-- The first fee is for the number of encoded selectors. The second
    fee is for the number of spans after expanding plural selectors. -/
def decode (ord : Option Nat) (tags : Bytes) (st : State) : Option (List Bytes × State) :=
  if tags.length ≤ 64 then
    if VM.units tags.length ≤ st.remaining then
      (collect st.registers ord tags [] st.banks).bind fun (parts, live) =>
        let left := st.remaining - VM.units tags.length
        if VM.units parts.length ≤ left then
          some (parts, {st with banks := live, remaining := left - VM.units parts.length})
        else none
    else none
  else none

theorem append.release (st : State) (ord : Option Nat) (parts : List Bytes) (sel : UInt8) :
    appendSegment ord parts sel st =
      (append st.registers ord st.banks parts sel).map fun (next, live) =>
        (next, {st with banks := live}) := by
  unfold appendSegment append
  split
  · cases st with
    | mk file banks =>
      cases banks with
      | nil => rfl
      | cons b banks =>
        by_cases room : sel.toNat - 127 ≤ b.values.length ∧ parts.length + (sel.toNat - 127) ≤ 64 <;>
          simp only [bank, List.getElem?_cons_zero, guard, bind, StateT.bind, pure, StateT.pure,
            Option.bind_some, room, ↓reduceIte] <;> rfl
  by_cases ok : parts.length < 64
  · simp only [guard, if_pos ok, bind, StateT.bind, pure, StateT.pure,
      Option.bind_some, SourceOp.value.release]
    cases SourceOp.value st.registers st.banks ord sel <;> rfl
  simp only [guard, if_neg ok]
  rfl

private theorem collect.release (st : State) (ord : Option Nat) (tags : Bytes)
    (parts : List Bytes) (indices : List Nat) (size : indices.length = tags.length) :
    (indices.foldlM (init := parts) fun acc _ => do
      let sel ← codeByte
      appendSegment ord acc sel : ReleaseMachine.Op (List Bytes)) {st with code := tags ++ st.code} =
      (collect st.registers ord tags parts st.banks).map fun (next, live) =>
        (next, {st with banks := live}) := by
  induction tags generalizing indices parts st with
  | nil =>
    have := List.eq_nil_of_length_eq_zero size
    subst indices
    rfl
  | cons sel tags ih =>
    cases indices with
    | nil => simp at size
    | cons i indices =>
      simp only [List.foldlM_cons, List.cons_append, bind, StateT.bind, codeByte, pure,
        Option.bind_some, append.release, collect]
      cases step : append st.registers ord st.banks parts sel with
      | none => rfl
      | some result =>
        obtain ⟨next, live⟩ := result
        exact ih {st with banks := live} next indices (Nat.succ.inj size)

theorem decode.release (st : State) (ord : Option Nat) (tags : Bytes) :
    segmentList ord tags.length {st with code := tags ++ st.code} = decode ord tags st := by
  unfold segmentList decode
  by_cases bound : tags.length ≤ 64
  · simp only [guard, if_pos bound, bind, StateT.bind, pure, StateT.pure, Option.bind_some, debit]
    by_cases enough : VM.units tags.length ≤ st.remaining
    · simp only [if_pos enough, Option.bind_some]
      have step := collect.release {st with remaining := st.remaining - VM.units tags.length}
        ord tags [] (List.range tags.length) List.length_range
      simp only [bind] at step
      rw [step]
      cases collect st.registers ord tags [] st.banks with
      | none => rfl
      | some result =>
        obtain ⟨parts, live⟩ := result
        by_cases last : VM.units parts.length ≤ st.remaining - VM.units tags.length <;>
          simp only [Option.map_some, Option.bind_some, last, ↓reduceIte] <;> rfl
    rw [if_neg enough, if_neg enough]
    rfl
  simp only [guard, if_neg bound]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
