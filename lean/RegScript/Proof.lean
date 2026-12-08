import RegScript.Execute

/-! Verification conditions for arbitrary wire programs. A postcondition can
observe failure, early success or the remaining work on normal exit. -/

namespace RegScript.Proof
open VM Wire

/-- Set 'failure' to True for partial correctness or False to prove a
satisfying execution. The same rules then handle both kinds of proof. -/
def observe (failure : Prop) (post : α → Prop) : Option α → Prop
  | none => failure
  | some v => post v

theorem observe_bind (failure : Prop) (post : β → Prop) (x : Option α) (f : α → Option β) :
    observe failure post (x.bind f) = observe failure (fun a => observe failure post (f a)) x := by
  cases x <;> rfl

private theorem observe_fold (failure : Prop) (post : Machine → Prop)
    (step : Nat → Machine → Option Machine) (indices : List Nat) (st : Machine) :
    observe failure post (indices.foldlM (fun s i => step i s) st) =
      indices.foldr (fun i cont s => observe failure cont (step i s)) post st := by
  induction indices generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldlM_cons, List.foldr_cons]
    cases h : step i st with
    | none => rfl
    | some next => exact ih next

mutual
  /-- Calculate obligations from the end of a sequence towards its beginning. -/
  def codeVC (ctx : Context) (iter : Option Nat) (failure : Prop)
      (code : List Instr) (post : Machine → Prop) : Machine → Prop :=
    match code with
    | [] => post
    | i :: rest => instrVC ctx iter failure i (codeVC ctx iter failure rest post)

  termination_by sizeOf code

  def instrVC (ctx : Context) (iter : Option Nat) (failure : Prop)
      (i : Instr) (post : Machine → Prop) (st : Machine) : Prop :=
    observe failure (fun paid =>
      match i with
      | .op offset header args =>
        observe failure post (if header.toNat / 16 = 11 then
          policy ctx iter offset (header.toNat % 16) args paid else base ctx iter header args paid)
      | .branch sel yes no =>
        observe failure (fun v =>
          match v with
          | [1] => codeVC ctx iter failure yes post paid
          | [] => codeVC ctx iter failure no post paid
          | _ => failure) (paid.source iter sel)
      | .loop count len body =>
        if count.toNat ≥ 2 && len > 0 then
          observe failure ((List.range count.toNat).foldr
            (fun j cont => codeVC ctx (some j) failure body cont) post) (paid.debit (units len))
        else failure) (st.debit 1)
  termination_by sizeOf i
end

mutual
  theorem codeVC_correct (ctx : Context) (iter : Option Nat) (f : Prop)
      (code : List Instr) (q : Machine → Prop) (s : Machine) :
      codeVC ctx iter f code q s = observe f q (execCode ctx iter code s) := by
    cases code with
    | nil => rw [codeVC]; rfl
    | cons i rest =>
      rw [codeVC, execCode, observe_bind, instrVC_correct]
      congr 1
      funext t
      exact codeVC_correct ctx iter f rest q t

  theorem instrVC_correct (ctx : Context) (iter : Option Nat) (f : Prop)
      (i : Instr) (q : Machine → Prop) (s : Machine) :
      instrVC ctx iter f i q s = observe f q (execInstr ctx iter i s) := by
    simp only [instrVC, execInstr]
    cases hd : s.debit 1 with
    | none => rfl
    | some paid =>
      cases i with
      | op => rfl
      | branch sel yes no =>
        simp only [observe, bind, Option.bind]
        cases hv : paid.source iter sel with
        | none => rfl
        | some val =>
          cases val with
          | nil => exact codeVC_correct ctx iter f no q paid
          | cons b bs =>
            cases bs with
            | cons => simp
            | nil =>
              by_cases hb : b = 1
              · subst b
                exact codeVC_correct ctx iter f yes q paid
              · simp [hb]
      | loop count len body =>
        simp only [observe, bind, Option.bind]
        by_cases ok : count.toNat ≥ 2 && len > 0
        · cases hp : paid.debit (units len) with
          | none => simp [ok, guard]
          | some next =>
            simp only [ok, if_true, guard, pure, repeatBody]
            change _ = observe f q (List.foldlM _ next (List.range count.toNat))
            rw [observe_fold]
            have he : (fun j cont => codeVC ctx (some j) f body cont) =
                (fun j cont s => observe f cont (execCode ctx (some j) body s)) := by
              funext j cont t
              exact codeVC_correct ctx (some j) f body cont t
            rw [he]
        · simp [ok, guard]; rfl
end

def leafVC (ctx : Context) (wire stream : Bytes) (budget : Nat)
    (claim : Option VM.Result → Prop) : Prop :=
  match Wire.scan wire with
  | .malformed => claim none
  | .success => claim (some .marker)
  | .program code => codeVC ctx none (claim none) code (fun s => claim (finish s))
      { stream, work := budget }

/-- The verification conditions are both necessary and sufficient in the VM semantics. -/
theorem leafVC_iff (ctx : Context) (wire stream : Bytes) (budget : Nat)
    (claim : Option VM.Result → Prop) :
    leafVC ctx wire stream budget claim ↔ claim (evalLeaf ctx wire stream budget) := by
  unfold leafVC evalLeaf
  cases Wire.scan wire with
  | malformed | success => rfl
  | program code =>
    dsimp only
    rw [codeVC_correct]
    cases execCode ctx none code { stream, work := budget } <;> rfl

/-- Compose proofs by supplying the postcondition of the suffix at the boundary. -/
theorem codeVC_append (ctx : Context) (iter : Option Nat) (f : Prop)
    (left right : List Instr) (q : Machine → Prop) :
    codeVC ctx iter f (left ++ right) q =
      codeVC ctx iter f left (codeVC ctx iter f right q) := by
  induction left with
  | nil => simp [codeVC]
  | cons i rest ih => simp only [List.cons_append, codeVC, ih]

/-- Prove the effect of a loop body once for a symbolic ordinal. The
invariant may track stream position, stack shape or work after each iteration.
The choice of `f` governs whether failure satisfies the claim. -/
theorem repeat_invariant (ctx : Context) (body : List Instr) (f : Prop)
    (invariant : Nat → Machine → Prop) (n : Nat) (s : Machine)
    (init : invariant 0 s)
    (step : ∀ j, j < n → ∀ t, invariant j t →
      codeVC ctx (some j) f body (invariant (j+1)) t) :
    observe f (invariant n) (repeatBody (fun j => execCode ctx (some j) body) n s) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have h := ih (fun j hj => step j (by omega))
    unfold repeatBody at *
    rw [List.range_succ, List.foldlM_append]
    cases he : (List.range n).foldlM (fun t j => execCode ctx (some j) body t) s with
    | none => simpa [he, observe] using h
    | some t =>
      have inv : invariant n t := by simpa [he, observe] using h
      simpa [List.foldlM_cons, codeVC_correct] using step n (by omega) t inv

/-- Apply a property to every possible witness supplied for this input. The
claim can refer to the witness, the transaction, or the observed outcome. -/
def inputVC (crypto : Host.Crypto) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (claim : Option Host.Result → Prop) : Prop :=
  match Host.prepare crypto tx idx witness with
  | none => claim none
  | some .depthZero => claim (some .depthZero)
  | some (.leaf ctx wire stream budget) =>
    leafVC ctx wire stream budget (fun outcome => claim (outcome.map .register))

theorem inputVC_iff (crypto : Host.Crypto) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (claim : Option Host.Result → Prop) :
    inputVC crypto tx idx witness claim ↔ claim (Host.validate crypto tx idx witness) := by
  unfold inputVC Host.validate
  cases Host.prepare crypto tx idx witness with
  | none => rfl
  | some entry =>
    cases entry with
    | depthZero => rfl
    | leaf ctx wire stream budget =>
      dsimp only
      rw [leafVC_iff]
      cases h : evalLeaf ctx wire stream budget <;> simp [h]

/-- A spending policy characterizes acceptance for every stream, including
invalid witnesses. See `leafVC_iff` for reducing the obligation to instructions. -/
def Implements (ctx : Context) (wire : Bytes) (budget : Bytes → Nat)
    (authorized : Bytes → Prop) : Prop :=
  ∀ stream, (evalLeaf ctx wire stream (budget stream)).isSome ↔ authorized stream

theorem implements_iff (ctx : Context) (wire : Bytes) (budget : Bytes → Nat)
    (authorized : Bytes → Prop) :
    Implements ctx wire budget authorized ↔ ∀ stream,
      leafVC ctx wire stream (budget stream) (fun r => r.isSome ↔ authorized stream) := by
  simp only [Implements, leafVC_iff]

end RegScript.Proof
