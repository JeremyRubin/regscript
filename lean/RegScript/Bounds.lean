import RegScript.Execute

namespace RegScript.Bounds

open VM Wire

mutual
  /-- Maximum dispatches on a single structural path through the program. -/
  def codeBound : List Instr → Nat
    | [] => 0
    | i :: rest => instrBound i + codeBound rest

  def instrBound : Instr → Nat
    | .op .. => 1
    | .branch _ yes no => 1 + max (codeBound yes) (codeBound no)
    | .loop count _ body => 1 + count.toNat * codeBound body
end

private abbrev Counted := Option (Machine × Nat)

private def followedBy (first : Counted) (rest : Machine → Counted) : Counted := do
  let (middle, a) ← first
  let (final, b) ← rest middle
  return (final, a + b)

private def iterations (step : Nat → Machine → Counted) (indices : List Nat)
    (s : Machine) : Counted :=
  match indices with
  | [] => some (s, 0)
  | i :: rest => followedBy (step i s) (iterations step rest)

mutual
  /-- Instrumented semantics. Each visited instruction contributes one
  dispatch; the opcode and its memory and budget effects are unchanged. -/
  def countCode (ctx : Context) (frame : ExecFrame) (code : List Instr) (st : Machine) :
      Option (Machine × Nat) :=
    match code with
    | [] => some (st, 0)
    | i :: rest => followedBy (countInstr ctx frame i st) (countCode ctx frame rest)

  def countInstr (ctx : Context) (frame : ExecFrame) (i : Instr) (st : Machine) :
      Option (Machine × Nat) := do
    match i with
    | .op .. => return (← execInstr ctx frame i st, 1)
    | .branch cond yes no =>
      let paid ← st.debit 1
      let body ← paid.source frame.ordinals.head? cond
      let (final, n) ← match body with
        | [1] => countCode ctx frame yes paid
        | [] => countCode ctx frame no paid
        | _ => none
      return (final, 1 + n)
    | .loop cnt len body =>
      let paid ← st.debit 1
      guard (cnt.toNat ≥ 2 && len > 0)
      let ready ← paid.debit (units len)
      let (final, n) ← iterations (fun i => countCode ctx (frame.enter i) body)
        (List.range cnt.toNat) ready
      return (final, 1 + n)
end

private def Agrees (limit : Nat) : Option Machine → Counted → Prop
  | some state, some (final,n) => final = state ∧ n ≤ limit
  | none, none => True
  | _, _ => False

private theorem agrees_seq {m n : Nat} {x : Option Machine} {xc : Counted}
    {f : Machine → Option Machine} {fc : Machine → Counted}
    (ha : Agrees m x xc) (hb : ∀ s, Agrees n (f s) (fc s)) :
    Agrees (m+n) (x.bind f) (followedBy xc fc) := by
  cases x with
  | none => cases xc <;> simp_all [Agrees, followedBy]
  | some mid =>
    cases xc with
    | none => contradiction
    | some counted =>
      obtain ⟨old,a⟩ := counted
      obtain ⟨rfl, ha⟩ := ha
      specialize hb old
      cases h : f old <;> cases hc : fc old <;> simp_all [Agrees, followedBy] <;> omega

private theorem agrees_charge {n cap : Nat} {x : Option Machine} {xc : Counted}
    (h : Agrees n x xc) (hcap : n ≤ cap) :
    Agrees (1+cap) x (do let (s,k) ← xc; return (s,1+k)) := by
  cases x <;> cases xc <;> simp_all [Agrees] <;> omega

private theorem agrees_loop (step : Nat → Machine → Option Machine)
    (counter : Nat → Machine → Counted) (limit : Nat)
    (h : ∀ i s, Agrees limit (step i s) (counter i s))
    (indices : List Nat) (s : Machine) :
    Agrees (indices.length * limit) (indices.foldlM (fun s i => step i s) s)
      (iterations counter indices s) := by
  induction indices generalizing s with
  | nil => simp [Agrees, iterations]
  | cons i rest ih =>
    simp only [List.length_cons, Nat.succ_mul, iterations, List.foldlM_cons]
    rw [Nat.add_comm]
    exact agrees_seq (h i s) ih

mutual
  private theorem agreeCode (ctx : Context) (frame : ExecFrame) (code : List Instr) (s : Machine) :
      Agrees (codeBound code) (execCode ctx frame code s) (countCode ctx frame code s) := by
    cases code with
    | nil => simp [Agrees, execCode, countCode, codeBound]
    | cons i rest =>
      simp only [execCode, countCode, codeBound]
      exact agrees_seq (agreeInstr ctx frame i s) (agreeCode ctx frame rest)

  private theorem agreeInstr (ctx : Context) (frame : ExecFrame) (i : Instr) (s : Machine) :
      Agrees (instrBound i) (execInstr ctx frame i s) (countInstr ctx frame i s) := by
    cases i with
    | op pos header args =>
      simp only [countInstr, instrBound]
      cases execInstr ctx frame (.op pos header args) s <;> simp [Agrees]
    | branch sel yes no =>
      simp only [execInstr, countInstr, instrBound]
      cases h : s.debit 1 with
      | none => simp [Agrees]
      | some paid =>
        simp only [bind, Option.bind]
        cases v : paid.source frame.ordinals.head? sel with
        | none => simp [Agrees]
        | some bs =>
          cases bs with
          | nil => exact agrees_charge (agreeCode ctx frame no paid) (Nat.le_max_right ..)
          | cons b more =>
            cases more with
            | cons => simp [Agrees]
            | nil =>
              by_cases hb : b = 1
              · subst b
                exact agrees_charge (agreeCode ctx frame yes paid) (Nat.le_max_left ..)
              · simp [hb, Agrees]
    | loop cnt len body =>
      simp only [execInstr, countInstr, instrBound]
      cases h : s.debit 1 with
      | none => simp [Agrees]
      | some paid =>
        by_cases ok : cnt.toNat ≥ 2 && len > 0
        · cases hpaid : paid.debit (units len) with
          | none => simp [ok,guard,hpaid,Agrees]
          | some ready =>
            simp only [bind, Option.bind, ok, guard, pure, if_true, hpaid, repeatBody]
            apply agrees_charge _ (Nat.le_refl _)
            simpa only [List.length_range] using
              agrees_loop _ _ (codeBound body) (fun i => agreeCode ctx (frame.enter i) body)
                (List.range cnt.toNat) ready
        · simp [ok, guard, failure, Alternative.failure, Agrees]
end

/-- The dispatch-counting evaluator and the VM agree after any instruction,
including a complete branch or repeat, from every initial machine. -/
theorem erase_countInstr (ctx : Context) (frame : ExecFrame) (i : Instr) (s : Machine) :
    (countInstr ctx frame i s).map Prod.fst = execInstr ctx frame i s := by
  have h := agreeInstr ctx frame i s
  cases he : execInstr ctx frame i s <;> cases hc : countInstr ctx frame i s <;> simp_all [Agrees]

/-- Counting preserves both failure and the complete final machine state. -/
theorem erase_countCode (ctx : Context) (frame : ExecFrame) (code : List Instr) (s : Machine) :
    (countCode ctx frame code s).map Prod.fst = execCode ctx frame code s := by
  have h := agreeCode ctx frame code s
  cases he : execCode ctx frame code s <;> cases hc : countCode ctx frame code s <;> simp_all [Agrees]

/-- Every successful execution stays within the statically computed bound. -/
theorem dispatches_le (ctx : Context) (frame : ExecFrame) (code : List Instr) (s final : Machine)
    (n : Nat) (h : countCode ctx frame code s = some (final,n)) : n ≤ codeBound code := by
  have hm := agreeCode ctx frame code s
  cases he : execCode ctx frame code s <;> simp_all [Agrees]

/-- The structural scan alone suffices to compute this upper bound.
A successful marker dispatches zero instructions. -/
def wireBound (wire : Bytes) : Option Nat :=
  match scan wire with
  | .malformed => none
  | .success => some 0
  | .program code => some (codeBound code)

def countLeaf (ctx : Context) (wire stream : Bytes) (budget : Nat) :
    Option (VM.Result × Nat) := do
  match scan wire with
  | .malformed => none
  | .success => return (.marker, 0)
  | .program code =>
    let (st, n) ← countCode ctx (ExecFrame.start wire code) code { stream, work := budget }
    return (← finish st, n)

/-- Erasing dispatch telemetry gives exactly the VM's answer on every wire
program, including scanner success and rejection by the final stack checks. -/
theorem erase_countLeaf (ctx : Context) (wire stream : Bytes) (budget : Nat) :
    (countLeaf ctx wire stream budget).map Prod.fst = evalLeaf ctx wire stream budget := by
  unfold countLeaf evalLeaf
  cases scan wire with
  | malformed => rfl
  | success => rfl
  | program code =>
    dsimp only
    rw [← erase_countCode]
    cases countCode ctx (ExecFrame.start wire code) code { stream, work := budget } with
    | none => rfl
    | some pair => cases hf : finish pair.1 <;> simp [hf]

/-- Every accepted stream for any wire program has a measured dispatch count
bounded by the same number, independently of the witness and transaction. -/
theorem accepted_dispatches {ctx : Context} {wire stream : Bytes} {budget : Nat} {r : VM.Result}
    (hr : evalLeaf ctx wire stream budget = some r) :
    ∃ limit n, wireBound wire = some limit ∧ countLeaf ctx wire stream budget = some (r,n) ∧
      n ≤ limit := by
  unfold wireBound countLeaf evalLeaf at *
  cases hs : scan wire with
  | malformed => simp [hs] at hr
  | success => simp [hs] at hr; subst r; exact ⟨0, 0, rfl, rfl, Nat.le_refl _⟩
  | program code =>
    let initial : Machine := { stream, work := budget }
    have he := erase_countCode ctx (ExecFrame.start wire code) code initial
    cases hc : countCode ctx (ExecFrame.start wire code) code initial with
    | none =>
      simp [hc] at he
      simp [hs, ← he, initial] at hr
    | some counted =>
      obtain ⟨st,n⟩ := counted
      have hn := dispatches_le ctx (ExecFrame.start wire code) code initial st n hc
      simp [hc] at he
      have hf : finish st = some r := by
        simpa [hs, ← he, initial] using hr
      refine ⟨codeBound code, n, rfl, ?_, hn⟩
      simpa [initial] using (show (do
        let (final, visits) ← countCode ctx (ExecFrame.start wire code) code initial
        return (← finish final, visits)) = some (r,n) by simp [hc, hf])

end RegScript.Bounds
