import RegScript.CSource.Value.SumLoop
import RegScript.CSource.Memory.OperandSize
import RegScript.CSource.Physical.Result
import RegScript.ReleaseOrdinary

namespace RegScript.CSource.Physical
open ReleaseWords ResidentRegisters

namespace Sum
open RestrictedC.Verifier

variable {ctx : Invocation}

private structure Locals where
  value : Option ValueInput := none
  pivot : Option UInt8 := none
  width : Option UInt8 := none

/-- Only a false test continues to the next part of the rejection
guard. A successful operand call saves the span without loading it. -/
private def check (ord : Option Nat) :
    Expr → Locals → (Locals → Step (Machine ctx) Unit) → Step (Machine ctx) Unit
  | .op "||" "int" left right, s, next =>
    check ord left s fun t => check ord right t next
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, Reader *, RsSpan *)"
        (.fn "rs_operand" "_Bool (Machine *, Reader *, RsSpan *)"))
      [.load (.param "m" "Machine *"),.load (.param "r" "Reader *"),
       .unary "&" "RsSpan *" (.var "value" "RsSpan")]), s, next => do
    let v ← (operandInput ord).run
    next {s with value := some v}
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Reader *, uint8_t *)" (.fn "rs_byte" "_Bool (Reader *, uint8_t *)"))
      [.load (.param "r" "Reader *"),.unary "&" "uint8_t *" (.var name "uint8_t")]), s, next => do
    let x ← codeByte.run
    match name with
    | "pivot" => next {s with pivot := some x}
    | "width" => next {s with width := some x}
    | _ => failure
  | .op ">" "int" (.load (.dot "len" "size_t" (.var "value" "RsSpan")))
      (.convert .integral "size_t" (.num n "int")), s, next => do
    let some v := s.value | failure
    if n ≥ 2^31 then failure else do
      guard (v.length.toUInt64 ≤ n.toUInt64)
      next s
  | .unary "!" "int" (.call "_Bool"
      (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
      [.load (.param "m" "Machine *"),.load (.dot "len" "size_t" (.var "value" "RsSpan"))]), s, next => do
    let some v := s.value | failure
    (debit v.length.toUInt64.toNat).run
    next s
  | _, _, _ => failure

private def finish (dst : Nat) (v : ValueInput) (pivot width : UInt8) : Step (Machine ctx) Unit :=
  fun m => do
    let out ← (SumLoop.checked SumLoop.code (m.value v) pivot width (List.replicate 8 0)).join
    (write dst out).run m

def run (ord : Option Nat) (dst : Nat) : Step (Machine ctx) Unit :=
  check ord SumLoop.code.tests {} fun s => match s.value, s.pivot, s.width with
    | some v, some pivot, some width => finish dst v pivot width
    | _, _, _ => failure

theorem run_eq (ord : Option Nat) (dst : Nat) :
    run (ctx := ctx) ord dst = (do
      let v ← (operandInput ord).run
      let pivot ← codeByte.run
      let width ← codeByte.run
      guard (v.length.toUInt64 ≤ 64)
      (debit v.length.toUInt64.toNat).run
      finish dst v pivot width) := by
  rfl

private theorem finish_eq (dst : Nat) (v : ValueInput) (pivot width : UInt8)
    (m : Machine ctx) (size : (m.value v).length ≤ 64) :
    (finish dst v pivot width m).map (fun (u,t) => (u,view t)) =
      (do
        let out ← liftM (ReleaseMachine.sumOut true (m.value v) pivot width)
        ReleaseMachine.write dst out) (view m) := by
  rw [finish,SumLoop.checked_eq _ _ _ _ size (by simp)]
  simp only [ReleaseMachine.sumOut,guard,size,↓reduceIte,pure_bind,ReleaseFieldOps.sum,Option.join_some]
  cases WordStore.serialize (BaseValue.sumLoop (m.value v) pivot).toUInt64 width with
  | none => rfl
  | some out => exact (write dst out).correct m

/-- The input span survives both byte reads and the debit. Only the
paid machine supplies the payload to the loop, even for a destination
that aliases the input. On any failure neither side yields a state. -/
theorem correct (ord : Option Nat) (dst : Nat) :
    EffectSimulation.Refines (view (ctx := ctx)) (run ord dst) (ReleaseMachine.sumAbs true ord dst) := by
  intro m
  rw [run_eq]
  unfold ReleaseMachine.sumAbs
  simp only [ReleaseMachine.readValue,ReleaseEffects.operand_eq,ReleaseEffects.choose_eq,
    bind,StateT.bind]
  rw [← (operand ord).correct m]
  simp only [operand,Source.load,ReleaseMachine.effects]
  rcases input : (operandInput ord).run m with _ | ⟨v,t⟩
  · rfl
  have live := (operandInput ord).live m v t input
  have size : (t.value v).length ≤ 520 :=
    operand_size (ord := ord) (m := m) (t := t)
      (by simp only [operand,Source.load,input,Option.map_some])
  have length : v.length.toUInt64.toNat = (t.value v).length := by
    rw [ValueInput.names_length live]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [Option.map_some,Option.bind_some]
  rw [← codeByte.correct t]
  rcases first : codeByte.run t with _ | ⟨pivot,u⟩
  · rfl
  simp only [Option.map_some,Option.bind_some]
  rw [← codeByte.correct u]
  rcases second : codeByte.run u with _ | ⟨width,z⟩
  · rfl
  simp only [Option.map_some,Option.bind_some]
  simp only [guard,UInt64.le_iff_toNat_le,length,↓reduceIte,
    show (64 : UInt64).toNat = 64 from rfl,ValueSum.bound]
  by_cases small : (t.value v).length ≤ 64
  case neg =>
    simp only [small,↓reduceIte]
    rfl
  simp only [small,↓reduceIte,pure,StateT.pure,Option.bind_some]
  rw [length,← (debit _).correct z]
  rcases paid : (debit (t.value v).length).run z with _ | ⟨_,w⟩
  · rfl
  have a := preserves_byte t pivot u first
  have b := preserves_byte u width z second
  have c := preserves_debit _ z _ w paid
  have same := (Machine.retained live (c.1.trans (b.1.trans a.1)) (c.2.trans (b.2.trans a.2))).2
  rw [← same] at small ⊢
  exact finish_eq dst v pivot width w small

end Sum

def sumAbs (ord : Option Nat) (dst : Nat) : Action ctx (ReleaseMachine.sumAbs true ord dst) :=
  ⟨Sum.run ord dst,Sum.correct ord dst⟩

end RegScript.CSource.Physical
