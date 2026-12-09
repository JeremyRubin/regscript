import RegScript.CSourcePolicyExecTruth

namespace RegScript.CSource.PolicyExec
open VM MixedExec

def KeepsSpan (s : State σ) (out : Option (State σ)) :=
  ∀ t, out = some t → t.code.toSpan = s.code.toSpan

theorem keepBind (o : Option α) (f : α → Option (State σ))
    (next : ∀ a, KeepsSpan s (f a)) : KeepsSpan s (o.bind f) := by
  cases o with
  | none => intro _ eq; contradiction
  | some a => exact next a

theorem keepsOperand (e : Env σ) (s : State σ) (ord : Option UInt8)
    (k : Operand.Borrow → State σ → Option (State σ)) (h : ∀ b t, KeepsSpan t (k b t)) :
    KeepsSpan s (withOperand e.fetch e s ord k) := by
  unfold withOperand Operand.call
  cases read : s.code.byte? e.program with
  | none => intro t eq; contradiction
  | some pair =>
    rcases pair with ⟨v,code⟩
    have eq : code = s.code.skip 1 := by
      unfold Reader.byte? Reader.load at read
      split at read
      · change none = some (v,code) at read; contradiction
      · simp_all +zetaDelta [Option.bind_eq_bind, Option.bind_eq_some_iff]
        grind
    subst code
    apply keepBind
    exact fun b => h b {s with code := s.code.skip 1}

theorem keepsInputs (e : Env σ) (s : State σ) (ord : Option UInt8) (binary : Bool)
    (k : Operand.Borrow → Operand.Borrow → State σ → Option (State σ))
    (h : ∀ a b t, KeepsSpan t (k a b t)) : KeepsSpan s (inputs e s ord binary k) := by
  apply keepsOperand
  intro x t
  cases binary with
  | false => exact h _ _ t
  | true => exact keepsOperand e t ord _ (h x)

theorem keepsWrite (e : Env σ) (s : State σ) (dst : Nat) (v : Operand.Borrow) :
    KeepsSpan s (writeBorrow e s dst v) := by
  intro t ht
  simp only [writeBorrow, Option.map_eq_some_iff] at ht
  obtain ⟨q, _, rfl⟩ := ht
  rfl

theorem keepsWord (e : Env σ) (s : State σ) (dst : Nat) (n : UInt64) :
    KeepsSpan s (putWord e s dst n) :=
  keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem keepsBool (e : Env σ) (s : State σ) (dst : Nat) (b : Bool) :
    KeepsSpan s (putBool e s dst b) :=
  keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem keepsTruth (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (kind : UInt8) (binary : Bool) : KeepsSpan s (truthOp e s ord dst kind binary) := by
  apply keepsInputs
  intro a b t
  apply keepBind
  intro w
  dsimp only
  split
  · exact keepsBool _ _ _ _
  split
  · split
    · intro _ eq; cases eq; rfl
    · intro _ eq; contradiction
  · exact keepsBool _ _ _ _

end RegScript.CSource.PolicyExec
