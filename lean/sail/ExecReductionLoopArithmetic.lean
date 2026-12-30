import ExecReductionLoopStep
import ExecReductionHamming

/-! One step of the four branch-free byte loops. The scalar and
    vector forms reverse the operands of MUL and the Hamming XOR. -/
namespace RegScript.RV64.SailProof.BaseOp.ReductionLoop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

open ReleaseReduction

variable {domain : Nat → Prop} {w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {start fuel acc : Nat} {x y : UInt8} {xs : List UInt8}
  {k : Kind} {vector : Bool}

private theorem nonzero (x y : UInt8) :
    rv.ltU 0 (rv.xor x.toNat y.toNat) = if x.toNat = y.toNat then 0 else 1 := by
  change sltu 0 (x.toNat ^^^ y.toNat) = _
  by_cases h : x.toNat = y.toNat
  · simp [sltu, h]
  have ne : x.toNat ^^^ y.toNat ≠ 0 := by
    intro eq
    apply h
    have back := congrArg (· ^^^ y.toNat) eq
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using back
  rw [sltu, if_pos (Nat.pos_of_ne_zero ne), if_neg h]

private theorem product {a b : Nat} (bound : acc+a*b < 2^32) :
    rv.plus (rv.mul a b) acc = acc+a*b := by
  change (a*b%2^64 + acc)%2^64 = _
  rw [Nat.mod_eq_of_lt (by omega : a*b < 2^64), Nat.mod_eq_of_lt (by omega)]
  omega

private def contribution (op : Alu) (k : Kind) (vector : Bool) (x y acc : Nat) :=
  match k with
  | .dot => op.plus (if vector then op.mul y x else op.mul x y) acc
  | .l2sq =>
    let d := op.minus x y
    let n := op.subWord (magnitude op d) (sign d)
    op.plus (op.mul n n) acc
  | .l0 => op.plus acc (op.ltU 0 (op.xor x y))
  | .hamming => op.plus acc (if vector then pop op x y else pop op y x)
  | .linf => acc

private theorem updateValue (op : Alu) (other : k ≠ .linf) :
    updated k vector op w x.toNat y.toNat (accReg k vector) =
      contribution op k vector x.toNat y.toNat (w (accReg k vector)) := by
  cases k <;> cases vector <;> first | contradiction | rfl

private theorem result (other : k ≠ .linf) (total : w (accReg k vector) = acc)
    (bound : ReleaseReduction.step k.mode acc (x,y) < 2^32) :
    updated k vector rv w x.toNat y.toNat (accReg k vector) = ReleaseReduction.step k.mode acc (x,y) := by
  have dot : rv.mul y.toNat x.toNat = rv.mul x.toNat y.toNat := by
    simp only [rv, mul, Nat.mul_comm y.toNat]
  have add {d : Nat} (ok : acc+d < 2^32) : rv.plus acc d = acc+d :=
    Nat.mod_eq_of_lt (by omega)
  rw [updateValue rv other, total]
  cases k
  · simp only [contribution, dot, ite_self]
    exact product bound
  · simp only [contribution, (absolute x y).2]
    exact product bound
  · contradiction
  · simp only [contribution, nonzero]
    exact add bound
  · simp only [contribution, pop_eq, Nat.xor_comm y.toNat x.toNat, ite_self]
    exact add bound

private theorem applied (other : k ≠ .linf) (total : w (accReg k vector) = acc)
    (bound : ReleaseReduction.step k.mode acc (x,y) < 2^32) :
    Applied k vector w (updated k vector rv w x.toNat y.toNat) (ReleaseReduction.step k.mode acc (x,y)) := by
  refine ⟨?_, ?_, ?_, result other total bound⟩
  · intro i h11 h12 h13 h14 h18 h19
    cases k <;> cases vector <;>
      simp [updated, loaded, counted, squared, advance, accReg, wide, put,
        h11, h12, h13, h14, h18, h19]
  · cases k <;> cases vector <;> rfl
  cases k <;> cases vector <;> rfl

theorem Arithmetic.run (code : Arithmetic (loadLinked text 0) start)
    (image : Link.Image text) (other : k ≠ .linf)
    (hit : Link.AtPC text domain s fuel (start+head k vector) w m)
    (left : SourceOp.Borrow domain m (w 18) (x::xs)) (right : Operand domain m w vector y)
    (total : w (accReg k vector) = acc) (bound : ReleaseReduction.step k.mode acc (x,y) < 2^32) :
    Stepped text domain s start k vector w m (ReleaseReduction.step k.mode acc (x,y)) := by
  have pos : 0 < branch k vector - head k vector := by
    cases k <;> cases vector <;> first | contradiction | decide
  refine ⟨_, _, applied other total bound, hit.then_segment image pos ?_⟩
  rw [code.body k other]
  exact pairLoads.run left right (.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.ReductionLoop
