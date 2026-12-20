import RegScript.HashPricingTrees
import RegScript.CSourceCharge

/-! Check the intermediates of a pricing program at the integer widths
selected by its C tree. Inputs and results stay in the nonnegative
range of int32_t, so signed operations and changes of type are exact. -/
namespace RegScript.RestrictedC.Pricing
open CSource.Charge (SizeABI spanUnits spanUnits_exact size_code)

def Op.safe (op : Op) (x y : Nat) : Prop :=
  match op with
  | .add => x + y < 2^31
  | .sub => y ≤ x
  | .mul => x * y < 2^31
  | .div | .rem => 0 < y

def Op.word (op : Op) (bits x y : Nat) : Nat :=
  let a := BitVec.ofNat bits x
  let b := BitVec.ofNat bits y
  match op with
  | .add => (a + b).toNat
  | .sub => (a - b).toNat
  | .mul => (a * b).toNat
  | .div => (a / b).toNat
  | .rem => (a % b).toNat

private theorem fits {bits n : Nat} (width : 32 ≤ bits) (h : n < 2^31) :
    (BitVec.ofNat bits n).toNat = n := by
  have room : 2^31 ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem Op.exact (op : Op) {bits x y : Nat} (width : 32 ≤ bits)
    (left : x < 2^31) (right : y < 2^31) (ok : op.safe x y) :
    op.word bits x y = op.eval x y ∧ op.eval x y < 2^31 := by
  have xx := fits width left
  have yy := fits width right
  have room : 2^31 ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by omega)
  cases op <;> simp only [safe,word,eval] at ok ⊢
  · rw [BitVec.toNat_add,xx,yy,Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,ok⟩
  · have le : BitVec.ofNat bits y ≤ BitVec.ofNat bits x := by
      rw [BitVec.le_def,xx,yy]
      exact ok
    rw [BitVec.toNat_sub_of_le le,xx,yy]
    exact ⟨rfl,by omega⟩
  · rw [BitVec.toNat_mul,xx,yy,Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl,ok⟩
  · rw [BitVec.toNat_udiv,xx,yy]
    exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.div_le_self x y) left⟩
  · rw [BitVec.toNat_umod,xx,yy]
    exact ⟨rfl,Nat.lt_trans (Nat.mod_lt x ok) right⟩

/-- Only the selected arm must be safe. A local initializer runs
unconditionally, even when the result does not use that local. -/
def Expr.safe (env : Arg → Nat) : Expr → Prop
  | .var x => env x < 2^31
  | .lit n => n < 2^31
  | .choose x a b => env x < 2^31 ∧ (if env x = 0 then b.safe env else a.safe env)
  | .units n w => n.safe env ∧ 0 < w ∧ n.eval generated env + w < 2^31
  | .blocks n => n.safe env ∧ n.eval generated env + 9 + 64 < 2^31
  | .bin op l r => l.safe env ∧ r.safe env ∧
      op.safe (l.eval generated env) (r.eval generated env)

def Program.safe (p : Program) (env : Arg → Nat) : Prop :=
  match p.bind with
  | none => p.result.safe env
  | some (a,e) => e.safe env ∧
      p.result.safe (fun v => if v == a then e.eval generated env else env v)

def Expr.word (abi : SizeABI) (pad : Nat → Nat) (env : Arg → Nat) : Expr → Nat
  | .var x => (BitVec.ofNat ((var x).bits abi.bits) (env x)).toNat
  | .lit n => (BitVec.ofNat 32 n).toNat
  | .choose x a b =>
    let test := BitVec.ofNat ((var x).bits abi.bits) (env x)
    let value := if test.toNat = 0 then b.word abi pad env else a.word abi pad env
    (BitVec.ofNat ((choose x a b).bits abi.bits) value).toNat
  | .units n w => spanUnits abi (n.word abi pad env) w
  | .blocks n => pad (n.word abi pad env)
  | .bin op l r =>
    op.word ((bin op l r).bits abi.bits) (l.word abi pad env) (r.word abi pad env)

def Program.word (p : Program) (abi : SizeABI) (pad : Nat → Nat) (env : Arg → Nat) :=
  let locals := match p.bind with
    | none => env
    | some (a,e) => fun v => if v == a then
        (BitVec.ofNat abi.bits (e.word abi pad env)).toNat else env v
  (BitVec.ofNat abi.bits (p.result.word abi pad locals)).toNat

def PaddingExact (pad : Nat → Nat) : Prop :=
  ∀ n, n + 9 + 64 < 2^31 → pad n = generated.blocks n

private theorem wide (abi : SizeABI) : 32 ≤ abi.bits := by cases abi <;> decide

theorem Expr.exact (e : Expr) (abi : SizeABI) {pad : Nat → Nat} (paddingOk : PaddingExact pad)
    (env : Arg → Nat) (h : e.safe env) :
    e.word abi pad env = e.eval generated env ∧ e.eval generated env < 2^31 := by
  induction e with
  | var x => exact ⟨fits (bits_ge _ _ (wide abi)) h,h⟩
  | lit n => exact ⟨fits (by decide : 32 ≤ 32) h,h⟩
  | bin op l r ihl ihr =>
    obtain ⟨hl,hr,ok⟩ := h
    rw [word,eval,(ihl hl).1,(ihr hr).1]
    exact op.exact (bits_ge _ _ (wide abi)) (ihl hl).2 (ihr hr).2 ok
  | choose x a b iha ihb =>
    obtain ⟨bound,ok⟩ := h
    simp only [word,eval,fits (bits_ge _ _ (wide abi)) bound]
    by_cases test : env x = 0 <;> simp only [test,↓reduceIte] at ok ⊢
    · rw [(ihb ok).1,fits (bits_ge _ _ (wide abi)) (ihb ok).2]
      exact ⟨rfl,(ihb ok).2⟩
    · rw [(iha ok).1,fits (bits_ge _ _ (wide abi)) (iha ok).2]
      exact ⟨rfl,(iha ok).2⟩
  | units n w ih =>
    obtain ⟨hn,pos,ok⟩ := h
    rw [word,eval,(ih hn).1,spanUnits_exact _ _ _ pos (by omega),size_code]
    change _ = unitsProgram.eval _ w ∧ unitsProgram.eval _ w < _
    rw [units_eval]
    exact ⟨rfl,Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)⟩
  | blocks n ih =>
    obtain ⟨hn,ok⟩ := h
    rw [word,eval,(ih hn).1,paddingOk _ ok]
    change _ = _ ∧ (n.eval generated env + 9 + 64 - 1) / 64 < _
    exact ⟨rfl,by omega⟩

theorem Program.exact (p : Program) (abi : SizeABI) {pad : Nat → Nat} (paddingOk : PaddingExact pad)
    (env : Arg → Nat) (h : p.safe env) :
    p.word abi pad env = p.run generated env ∧ p.run generated env < 2^31 := by
  unfold safe at h
  unfold word run
  cases init : p.bind with
  | none =>
    rw [init] at h
    have result := p.result.exact abi paddingOk env h
    simp only [result.1,fits (wide abi) result.2,true_and]
    exact result.2
  | some pair =>
    obtain ⟨a,e⟩ := pair
    rw [init] at h
    obtain ⟨he,ok⟩ := h
    have first := e.exact abi paddingOk env he
    have result := p.result.exact abi paddingOk _ ok
    simp only [first.1,fits (wide abi) first.2,result.1,fits (wide abi) result.2,true_and]
    exact result.2

end RegScript.RestrictedC.Pricing
