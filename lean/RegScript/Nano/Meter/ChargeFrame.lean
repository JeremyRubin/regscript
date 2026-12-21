import RegScript.Nano.Arithmetic.Charge
import RegScript.Nano.Program.PortProgram
import RegScript.Nano.Operand.Route

namespace RegScript.NanoBase.ChargeFrame
open Std.Tactic.BVDecide CandidateProbe OperandFrame

structure Ports (n : Nat) where
  current : Fin 128 → Fin n
  left : Fin 64 → Fin n
  right : Fin 64 → Fin n
  wide : Fin n

private def inputs (p : Ports n) : Lean.RArray (PortProgram.Port n) :=
  .branch 2 (.branch 1 (.leaf ⟨128,p.current⟩) (.leaf ⟨64,p.left⟩))
    (.branch 3 (.leaf ⟨64,p.right⟩) (.leaf ⟨1,fun _ => p.wide⟩))

private def expression (enter : Bool) := ArithmeticCharge.update enter (.var 0) (.var 1) (.var 2) (.var 3)

def count (enter : Bool) := (Circuit.wordProgram (expression enter)).size

private def countByMode : Bool → Nat
  | false => (Circuit.wordProgram (expression false)).size
  | true => (Circuit.wordProgram (expression true)).size

@[csimp] private theorem count_cached : count=countByMode := by
  funext mode;cases mode <;> rfl

private def calculate (enter : Bool) (p : Ports n) (src : Layout n frame)
    (scratch : Layout (count enter) frame) (out : Layout 129 frame) : Body frame :=
  (Circuit.wordProgram (expression enter)).call src scratch out (PortProgram.wire (inputs p))

/-- The output can place the low 128 pins back on top of the current
counters. Pin 128 aborts an unfunded update before any destination write. -/
def body (enter : Bool) (p : Ports n) (src : Layout n frame)
    (scratch : Layout (count enter) frame) (out : Layout 129 frame) : Body frame :=
  .seq (calculate enter p src scratch out) (.branch (out.pin 128) .skip .reject)

def counters (out : Layout 129 n) (f : Frame n) :=
  ExecMeter.unpack ((bits (out.get f)).extractLsb' 0 128)

def reference (enter : Bool) (p : Ports n) (f : Frame n) :=
  ArithmeticCharge.expected enter (ExecMeter.unpack (bits (fun i => f (p.current i))))
    (number f p.left) (number f p.right) (f p.wide).toNat

private theorem bit (b : Bool) : (bits (fun _ : Fin 1 => b)).toNat = b.toNat := by
  have h : bits (fun _ : Fin 1 => b) = BitVec.ofBool b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have z : i=0 := by omega
    subst i; rw [bits_at (fun _ : Fin 1 => b) ⟨0,by decide⟩]; cases b <;> rfl
  rw [h]; cases b <;> rfl

private theorem calculate_eq (enter : Bool) (p : Ports n) (src : Layout n frame)
    (scratch : Layout (count enter) frame) (out : Layout 129 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (off : ∀ i, out.localPin (scratch.pin i) = none) :
    ∃ g, run (calculate enter p src scratch out) f = some g ∧
      ExecMeter.answer (bits (out.get g)) = reference enter p (src.get f) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let a := PortProgram.assign (src.get f) (inputs p)
  obtain ⟨g,ran,pins,rest⟩ := Circuit.call_eq (expression enter) src scratch out
    (PortProgram.wire (inputs p)) f a apart off (PortProgram.wire_eq _ _)
  refine ⟨g,ran,?_,rest⟩
  have actual : bits (out.get g) = (expression enter).eval a :=
    BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (pins ⟨i,hi⟩)
  rw [actual,expression,ArithmeticCharge.update_eq]
  exact congrArg (ArithmeticCharge.expected enter _ _ _) (bit (src.get f p.wide))

theorem body_eq (enter : Bool) (p : Ports n) (src : Layout n frame)
    (scratch : Layout (count enter) frame) (out : Layout 129 frame) (f : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (off : ∀ i, out.localPin (scratch.pin i) = none) :
    (run (body enter p src scratch out) f).map (counters out) = reference enter p (src.get f) := by
  obtain ⟨g,ran,h,_⟩ := calculate_eq enter p src scratch out f apart off
  have flag : (bits (out.get g)).getLsbD 128 = g (out.pin 128) := bits_at (out.get g) ⟨128,by decide⟩
  rw [←h,body,run,ran,Option.bind_some,ExecMeter.answer,flag]
  cases ok : g (out.pin 128) <;> simp only [run,ok,Bool.false_eq_true,if_false,if_true,
    Option.map_some,Option.map_none] <;> rfl

theorem preserves (enter : Bool) (p : Ports n) (src : Layout n frame)
    (scratch : Layout (count enter) frame) (out : Layout 129 frame) (f g : Frame frame)
    (apart : ∀ i, scratch.localPin (src.pin i) = none) (off : ∀ i, out.localPin (scratch.pin i) = none)
    (ok : run (body enter p src scratch out) f = some g) :
    ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  obtain ⟨u,ran,_,rest⟩ := calculate_eq enter p src scratch out f apart off
  rw [body,run,ran,Option.bind_some] at ok
  cases h : u (out.pin 128) <;> simp [run,h] at ok
  exact ok ▸ rest

end RegScript.NanoBase.ChargeFrame
