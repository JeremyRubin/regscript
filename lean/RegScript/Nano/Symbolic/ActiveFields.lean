import RegScript.Nano.Symbolic.ActiveChain

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage Extensions

variable {env : BVExpr.Assignment} {ctx : VM.Context}

/-- Only the transaction or bank bounds are public. A register index is
still a symbolic 64-bit word, including when the enclosing loop is static. -/
def indexed (x : BVExpr 64) (n : Nat) (k : Nat → Handler) : Handler :=
  fun args s => lengths x (fun i => k i args s) (min n (2^64))

theorem indexed_eq (x : BVExpr 64) (n : Nat) {k : Nat → Handler}
    {g : Nat → ReleaseMachine.Op Unit}
    (step : ∀ i, i < n → Correct env ctx (k i) (g i))
    (outside : ∀ i, n ≤ i → g i = failure) :
    Correct env ctx (indexed x n k) (g (value64 env x).toNat) := by
  intro args s t h
  rw [indexed, lengths_eq _ _ _ _ (Nat.min_le_right ..)]
  have bound : (value64 env x).toNat < 2^64 := (value64 env x).toNat_lt
  split
  · exact step _ (by omega) _ s t h
  · rw [outside _ (by omega)]
    exact .none

private def txRead (tx : TxGet.Context) (dst : Nat) (field : TxGet.Field) : Handler :=
  decoded (TxGet.read tx field) fun ⟨value,ticks⟩ =>
    charge (ticks - 1) (lastStep (write dst (value.map literal)))

private theorem txRead_eq (tx : TxGet.Context) (dst : Nat) (field : TxGet.Field) :
    Correct env ctx (txRead tx dst field) (do
      let (value,ticks) ← liftM (TxGet.read tx field)
      ReleaseMachine.debit (ticks - 1)
      ReleaseMachine.write dst value) := by
  refine decoded_eq _ fun ⟨value,ticks⟩ => charge_eq _ ?_
  simpa only [literal_eq] using (writeLast_eq (env := env) (ctx := ctx) dst (value.map literal))

private def txLimit (tx : TxGet.Context) (sel : UInt8) : Nat :=
  if sel.toNat < 11 then tx.tx.inputs.length else tx.tx.outputs.length

private theorem outsideTx (tx : TxGet.Context) (sel : UInt8) (field : Nat → TxGet.Field)
    (assigned : query sel = some (.indexed field)) (i : Nat) (outside : txLimit tx sel ≤ i) :
    TxGet.read tx (field i) = none := by
  unfold query at assigned
  split at assigned <;> simp at assigned
  all_goals
    subst field
    simp [txLimit] at outside
    first | exact (TxGet.missing_input tx i outside).1
          | exact (TxGet.missing_input tx i outside).2.1
          | exact (TxGet.missing_input tx i outside).2.2.1
          | exact (TxGet.missing_input tx i outside).2.2.2.1
          | exact (TxGet.missing_input tx i outside).2.2.2.2
          | exact (TxGet.missing_output tx i outside).1
          | exact (TxGet.missing_output tx i outside).2

def txGet (tx : TxGet.Context) (os : List Nat) (dst : Nat) : Handler :=
  nextByte fun sel =>
  decoded (query sel) fun
    | .direct field => txRead tx dst field
    | .indexed field => readNumber os fun x =>
      indexed x (txLimit tx sel) fun i => txRead tx dst (field i)

theorem txGet_eq (tx : TxGet.Context) (os : List Nat) (dst : Nat) :
    Correct env ctx (txGet tx os dst) (Extensions.txGet tx os.head? dst) := by
  unfold txGet Extensions.txGet
  refine nextByte_eq fun sel => ?_
  cases assigned : query sel with
  | none => intro args s t _; exact .none
  | some kind =>
    cases kind with
    | direct field => exact txRead_eq tx dst field
    | indexed field =>
      rw [show (liftM (some (Query.indexed field)) : ReleaseMachine.Op Query) =
        pure (.indexed field) from rfl, pure_bind]
      simp only [decoded, pure_bind]
      refine readNumber_eq os fun x => ?_
      refine indexed_eq x (txLimit tx sel) (fun i _ => txRead_eq tx dst (field i)) ?_
      intro i outside
      rw [outsideTx tx sel field assigned i outside]
      rfl

def initial (dst : Nat) : Handler :=
  nextByte fun _ => nextByte fun id =>
    decoded initialStates[id.toNat - 16]? fun bytes =>
      lastStep (write dst (bytes.map literal))

theorem initial_eq (tx : TxGet.Context) (host : ReleaseMachine.Host) (os : List Nat) (dst : Nat) :
    Correct env ctx (initial dst) (Opcode.initial.perform tx host os.head? dst) := by
  unfold initial Opcode.perform
  refine nextByte_eq fun _ => nextByte_eq fun id => decoded_eq _ fun bytes => ?_
  simpa only [literal_eq] using (writeLast_eq (env := env) (ctx := ctx) dst (bytes.map literal))

end RegScript.NanoBase.Symbolic.Frame
