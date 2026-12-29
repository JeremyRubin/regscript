import RegScript.Nano.CPU.Clock
import RegScript.Nano.Curve.Field
import RegScript.Nano.Admission.HeaderFacts

namespace RegScript.NanoBase.CPU
open Std.Tactic.BVDecide CompiledMerkle HeaderFacts

/-- The register file is addressed by public ROM fields. Only two
source bits, a destination bit and the control signals enter the ALU. -/
structure Inputs (w : Nat) where
  delay : BVExpr w
  slots : BVExpr w
  alive : Bit
  kill : Bit
  test : Bit
  left : Bit
  right : Bit
  old : Bit

structure Outputs (w : Nat) where
  delay : BVExpr w
  alive : Bit
  result : Bit

def circuit (x : Inputs w) : Outputs w :=
  let busy := Field.nonzero x.delay
  let dec := BVExpr.bin x.delay .add (.const (-1))
  let load := HeaderFacts.select x.test (.const 0) x.slots
  let keep := BVExpr.bin busy .or (.un .not x.kill)
  ⟨HeaderFacts.select busy dec load, .bin x.alive .and keep,
    HeaderFacts.select busy x.old (.un .not (.bin x.left .and x.right))⟩

/-- Ports 0 and 1 have the public counter width. Ports 2 through 7
are the single-bit signals in Inputs order. -/
def netlist (w : Nat) : Outputs w :=
  circuit ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7⟩

structure Wires (n w : Nat) where
  delay : BVExpr w
  alive : Bit
  data : Fin n → Bit

def Wires.read (env : BVExpr.Assignment) (s : Wires n w) : State n :=
  if flag env s.alive then ⟨(s.delay.eval env).toNat, some (fun i => flag env (s.data i))⟩
  else ⟨0,none⟩

private def bit (v : Bool) : Bit := .const (BitVec.ofBool v)

def Op.dst : Op n → Option (Fin n)
  | .literal i _ | .nand i _ _ => some i
  | _ => none

def route (s : Wires n w) (op : Op n) : Inputs w :=
  let base : Inputs w :=
    ⟨s.delay, .const (BitVec.ofNat w op.slots), s.alive, bit false, bit false,
      bit false, bit false, bit false⟩
  match op with
  | .idle | .skip _ => base
  | .reject => {base with kill := bit true}
  | .inhibit i _ => {base with test := s.data i}
  | .literal i v => {base with old := s.data i, left := bit (!v), right := bit (!v)}
  | .nand i a b => {base with old := s.data i, left := s.data a, right := s.data b}

def tick (s : Wires n w) (op : Op n) : Wires n w :=
  let out := circuit (route s op)
  ⟨out.delay, out.alive, fun i => if op.dst = some i then out.result else s.data i⟩

private theorem busy_eq (env : BVExpr.Assignment) (x : BVExpr w) :
    flag env (Field.nonzero x) = decide ((x.eval env).toNat ≠ 0) :=
  Field.nonzero_eq x env

private theorem bit_eq (env : BVExpr.Assignment) (b : Bool) : flag env (bit b) = b := by
  simp [bit,flag]

private theorem flag_not (env : BVExpr.Assignment) (b : Bit) :
    flag env (.un .not b) = !(flag env b) := by simp [flag]
private theorem flag_and (env : BVExpr.Assignment) (x y : Bit) :
    flag env (.bin x .and y) = (flag env x && flag env y) := by simp [flag]
private theorem flag_or (env : BVExpr.Assignment) (x y : Bit) :
    flag env (.bin x .or y) = (flag env x || flag env y) := by simp [flag]
private theorem flag_mux (env : BVExpr.Assignment) (p x y : Bit) :
    flag env (HeaderFacts.select p x y) = if flag env p then flag env x else flag env y := by
  unfold flag
  rw [HeaderFacts.select_eq]; simp only [flag]; split <;> simp_all

private theorem dec_eq (x : BitVec w) (h : x.toNat ≠ 0) :
    (x + -1).toNat = x.toNat - 1 := by
  have hw : 1 < 2^w := by have := x.isLt; omega
  have one : (1 : BitVec w).toNat = 1 := Nat.mod_eq_of_lt hw
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by rw [BitVec.le_def,one]; omega), one]

theorem tick_eq (env : BVExpr.Assignment) (s : Wires n w) (op : Op n)
    (fit : op.slots < 2^w) :
    (tick s op).read env = step (s.read env) op := by
  cases op <;>
    simp only [Wires.read, tick, circuit, route, Op.dst, Op.slots, flag_and, flag_or,
      flag_not, bit_eq, busy_eq, HeaderFacts.select_eq, BVExpr.eval_const, BVExpr.eval_bin,
      BVBinOp.eval_add] at * <;>
    cases alive : flag env s.alive <;> simp [-BitVec.toNat_add] <;>
    cases delay : (s.delay.eval env).toNat <;>
    simp [step, Nat.mod_eq_of_lt fit, -BitVec.toNat_add]
  all_goals try
    have hd : (s.delay.eval env + -1#w).toNat = (s.delay.eval env).toNat - 1 :=
      dec_eq _ (by omega)
    rw [hd, delay]
  all_goals try simp only [Nat.add_sub_cancel, true_and]
  case inhibit.true.zero test slots => by_cases h : flag env (s.data test) = true <;> simp [h, Nat.mod_eq_of_lt fit]
  all_goals
    funext j
    split
    · subst j
      rw [flag_mux, busy_eq, delay, flag_not, flag_and]
      simp [bit_eq]
    · rename_i h
      simp [Ne.symm h]

def clocks (fetch : Nat → Op n) : Nat → Wires n w → Wires n w
  | 0, s => s
  | k+1, s => clocks (fun i => fetch (i+1)) k (tick s (fetch 0))

theorem clocks_eq (env : BVExpr.Assignment) (fetch : Nat → Op n) (k : Nat) (s : Wires n w)
    (fit : ∀ i, i < k → (fetch i).slots < 2^w) :
    (clocks fetch k s).read env = drive fetch k (s.read env) := by
  induction k generalizing fetch s with
  | zero => rfl
  | succ k ih =>
    rw [clocks, drive, ih _ _ (fun i h => fit (i+1) (by omega)), tick_eq env _ _ (fit 0 (by omega))]

def ROM.width (r : ROM n) := r.cycles.log2 + 1

def unroll (c : Body n) (pins : Fin n → Bit) : Wires n (compile c).width :=
  let r := compile c
  clocks r.fetch r.cycles ⟨.const 0, bit true, pins⟩

theorem unroll_eq (env : BVExpr.Assignment) (c : Body n) (pins : Fin n → Bit) :
    (unroll c pins).read env = ⟨0, run c (fun i => flag env (pins i))⟩ := by
  dsimp only [unroll]
  refine Eq.trans (clocks_eq env (compile c).fetch (compile c).cycles
    (w := (compile c).width) ⟨.const 0, bit true, pins⟩
    (fun i h => Nat.lt_of_le_of_lt (fits c i h) Nat.lt_log2_self)) ?_
  simp only [Wires.read, bit_eq, ↓reduceIte, BVExpr.eval_const]
  exact compile_eq c (fun i => flag env (pins i))

end RegScript.NanoBase.CPU
