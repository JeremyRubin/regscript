import RegScript.Nano.Ordinary.Row
import RegScript.Nano.Operand.Route
import RegScript.Nano.Control.LocalCall

namespace RegScript.NanoBase.OrdinaryRow
open Std.Tactic.BVDecide ValueProgram CandidateProbe

abbrev PacketWidth := ValueProgram.Width+129

def expression (op : Op) : BVExpr PacketWidth :=
  let y : Row := if binary op then .var 1 else ValueProgram.literal []
  let fee : BVExpr 64 := if binary op then .var 3 else .const 0
  .append (output op (.var 0) y) (validates op (.var 0) (billed (.var 4) (.var 2) fee (tariff op (.var 0) y))) rfl

def circuit (op : Op) := Circuit.wordProgram (expression op)

structure Inputs (n : Nat) where
  left : Fin Width → Fin n
  right : Fin Width → Fin n
  leftCost : Fin 64 → Fin n
  rightCost : Fin 64 → Fin n
  counters : Fin 128 → Fin n

private def ports (p : Inputs n) : Lean.RArray (PortProgram.Port n) :=
  .branch 3 (.branch 2 (.branch 1 (.leaf ⟨Width,p.left⟩) (.leaf ⟨Width,p.right⟩)) (.leaf ⟨64,p.leftCost⟩))
    (.branch 4 (.leaf ⟨64,p.rightCost⟩) (.leaf ⟨128,p.counters⟩))

def observe (v : BitVec PacketWidth) := (ExecMeter.answer (v.extractLsb' 0 129)).map
  (fun counters => (counters,read (v.extractLsb' 129 Width)))

def funded (op : Op) (p : Inputs n) (f : Frame n) := do
  let x := read (bits fun i => f (p.left i))
  let y := if binary op then read (bits fun i => f (p.right i)) else []
  let r := if binary op then OperandFrame.number f p.rightCost else 0
  let c ← ArithmeticCharge.expected false (ExecMeter.unpack (bits fun i => f (p.counters i))) (OperandFrame.number f p.leftCost) r 0
  let t ← ArithmeticCharge.expected false c (cost op x y) 0 0
  return (t,result op x y)

def expected (op : Op) (p : Inputs n) (f : Frame n) :=
  if valid op (read (bits fun i => f (p.left i))) then funded op p f else none

theorem eval_eq (op : Op) (p : Inputs n) (f : Frame n)
    (hx : (read (bits fun i => f (p.left i))).length≤520)
    (hy : binary op=true → (read (bits fun i => f (p.right i))).length≤520) :
    observe ((expression op).eval (PortProgram.assign f (ports p)))=expected op p f := by
  let a := PortProgram.assign f (ports p)
  let y : Row := if binary op then .var 1 else ValueProgram.literal []
  let fee : BVExpr 64 := if binary op then .var 3 else .const 0
  let x : Row := .var 0
  let m := validates op x (billed (.var 4) (.var 2) fee (tariff op x y))
  have xeq : read (x.eval a)=read (bits fun i => f (p.left i)) := rfl
  have yeq : read (y.eval a)=if binary op then read (bits fun i => f (p.right i)) else [] := by
    unfold y
    split <;> rename_i h
    · rfl
    · exact literal_eq [] a (by decide)
  have feq : (fee.eval a).toNat=if binary op then OperandFrame.number f p.rightCost else 0 := by unfold fee; split <;> rfl
  have fits : (read (y.eval a)).length≤520 := by rw [yeq];split <;> first | apply hy (by assumption) | decide
  have upper : ((output op x y).eval a ++ m.eval a).extractLsb' 129 Width=(output op x y).eval a :=
    BitVec.extractLsb'_append_eq_left
  have lower : ((output op x y).eval a ++ m.eval a).extractLsb' 0 129=m.eval a := by
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_eq_self]
  change (ExecMeter.answer (((output op x y).eval a ++ m.eval a).extractLsb' 0 129)).map _=_
  rw [lower]
  change (ExecMeter.answer (m.eval a)).map (fun c => (c, read (((output op x y).eval a ++ m.eval a).extractLsb' 129 Width))) = _
  rw [upper,output_eq op x y a (xeq.symm ▸ hx) fits]
  dsimp only [m]
  rw [validates_eq op x _ a (xeq.symm ▸ hx),xeq]
  unfold expected
  by_cases ok : valid op (read (bits fun i => f (p.left i)))=true
  · simp only [ok,if_true]
    rw [billed_eq,tariff_eq,feq,xeq,yeq]
    dsimp only [funded]
    have assoc (v : Option ExecMeter.Counters) (pay : ExecMeter.Counters → Option ExecMeter.Counters) (b : Bytes) :
        (v.bind pay).map (fun c => (c,b)) = (v.bind fun c => (pay c).bind fun d => some (d,b)) := by
      cases v with
      | none => rfl
      | some c => simp only [Option.bind_some]; cases pay c <;> rfl
    exact assoc _ _ _
  · simp [ok]

/-- A call rejects an unpaid result before it can be published. -/
def call (op : Op) (p : Inputs n) (src : Layout n frame) (scratch : Layout (circuit op).size frame)
    (out : Layout PacketWidth frame) : Body frame :=
  .seq ((circuit op).call src scratch out (PortProgram.wire (ports p))) (.branch (out.pin 128) .skip .reject)

def execute (op : Op) (p : Inputs n) (src : Layout n frame) (scratch : Layout (circuit op).size frame)
    (out : Layout PacketWidth frame) (f : Frame frame) : Option (Frame frame) :=
  ((circuit op).localCall src scratch out (PortProgram.wire (ports p)) f).bind
    (fun g => if g (out.pin 128) then some g else none)

theorem execute_eq (op : Op) (p : Inputs n) (src : Layout n frame) (scratch : Layout (circuit op).size frame)
    (out : Layout PacketWidth frame) (f : Frame frame)
    (off : ∀ i, scratch.localPin (src.pin i)=none) (away : ∀ i, out.localPin (scratch.pin i)=none) :
    run (call op p src scratch out) f=execute op p src scratch out f := by
  unfold call execute
  rw [run,Circuit.WordProgram.localCall_eq _ _ _ _ _ f off away]
  congr 1

theorem call_eq (op : Op) (p : Inputs n) (src : Layout n frame) (scratch : Layout (circuit op).size frame)
    (out : Layout PacketWidth frame) (f : Frame frame)
    (hx : (read (bits fun i => src.get f (p.left i))).length≤520)
    (hy : binary op=true → (read (bits fun i => src.get f (p.right i))).length≤520)
    (off : ∀ i, scratch.localPin (src.pin i)=none) (away : ∀ i, out.localPin (scratch.pin i)=none) :
    (run (call op p src scratch out) f).bind (fun g => observe (bits (out.get g)))=expected op p (src.get f) := by
  let a := PortProgram.assign (src.get f) (ports p)
  obtain ⟨g,ran,proj,_⟩ := Circuit.call_eq (expression op) src scratch out (PortProgram.wire (ports p)) f a off away (PortProgram.wire_eq _ _)
  change run ((circuit op).call src scratch out (PortProgram.wire (ports p))) f=some g at ran
  have packet : bits (out.get g)=(expression op).eval a := BitVec.eq_of_getLsbD_eq fun i hi =>
    (bits_at _ ⟨i,hi⟩).trans (proj ⟨i,hi⟩)
  have check : ((bits (out.get g)).extractLsb' 0 129).getLsbD 128=g (out.pin 128) := by
    rw [BitVec.getLsbD_extractLsb',show decide (128<129)=true from rfl,Bool.true_and,Nat.zero_add]
    exact bits_at _ (128 : Fin PacketWidth)
  rw [←eval_eq op p (src.get f) hx hy,←packet,call,run,ran,Option.bind_some,run]
  cases h : g (out.pin 128) with
  | true => rfl
  | false => simp only [Bool.false_eq_true,if_false,run,Option.bind_none,observe,ExecMeter.answer,check,h,Option.map_none]

/-- Bit 129 is the live marker of the row immediately after the 129
meter and admission pins. A written result is always an occupied row. -/
theorem call_present (op : Op) (p : Inputs n) (src : Layout n frame) (scratch : Layout (circuit op).size frame)
    (out : Layout PacketWidth frame) (f g : Frame frame)
    (off : ∀ i, scratch.localPin (src.pin i)=none) (away : ∀ i, out.localPin (scratch.pin i)=none)
    (publish : writes op=true) (ran : run (call op p src scratch out) f=some g) : g (out.pin 129)=true := by
  let a := PortProgram.assign (src.get f) (ports p)
  obtain ⟨v,step,proj,_⟩ := Circuit.call_eq (expression op) src scratch out (PortProgram.wire (ports p)) f a off away
    (PortProgram.wire_eq _ _)
  change run ((circuit op).call src scratch out (PortProgram.wire (ports p))) f=some v at step
  rw [call,run,step,Option.bind_some,run] at ran
  split at ran
  · cases ran
    apply (proj 129).trans
    change ((_ ++ _ : BitVec PacketWidth).getLsbD 129)=true
    rw [BitVec.getLsbD_append,if_neg (by decide : ¬129<129)]
    exact output_present op _ _ a publish
  · contradiction

end RegScript.NanoBase.OrdinaryRow
