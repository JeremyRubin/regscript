import RegScript.Nano.Operand.ALU

namespace RegScript.NanoBase.OperandFrame.ProductALU
open Std.Tactic.BVDecide CandidateProbe PortProgram

structure Pins (n : Nat) where
  selector : Fin 4 → BytePins n
  value : Fin 4 → RowPins n

private def ports (p : Pins n) : Lean.RArray (Port n) :=
  let pair := fun (i : Fin 4) =>
    Lean.RArray.branch (2*i.val+1) (.leaf (Port.mk 8 (p.selector i))) (.leaf (Port.mk Width (p.value i)))
  .branch 4 (.branch 2 (pair 0) (pair 1)) (.branch 6 (pair 2) (pair 3))

private def input (i : Fin 4) :=
  ValueNumber.result 8 (.var (2*i.val)) (.var (2*i.val+1))

/-- Plain MUL has no third or fourth read. Its missing addends are
valid zero words regardless of the contents of the spare rows. -/
def expression (accumulate : Bool) : ValueALU.Packet :=
  let zero := BVExpr.const (BitVec.ofNat 65 (2^64))
  ValueALU.mulAddPacket (input 0) (input 1)
    (if accumulate then input 2 else zero) (if accumulate then input 3 else zero)

def circuit (accumulate : Bool) := Circuit.wordProgram (expression accumulate)

def compute (accumulate : Bool) (p : Pins n) (src : Layout n frame)
    (scratch : Layout (circuit accumulate).size frame) (out : Layout PacketWidth frame) : Body frame :=
  (circuit accumulate).call src scratch out (wire (ports p))

def operand (p : Pins n) (f : Frame n) (i : Fin 4) :=
  ReleaseWords.numeric (octet f (p.selector i)) (row f (p.value i))

def fits (p : Pins n) (f : Frame n) (i : Fin 4) :=
  ValueNumber.Sufficient 8 (octet f (p.selector i)) (row f (p.value i))

def result (accumulate : Bool) (read : Fin 4 → Option UInt64) := do
  let a ← read 0
  let b ← read 1
  let c ← if accumulate then read 2 else some 0
  let d ← if accumulate then read 3 else some 0
  let t := a.toNat*b.toNat + c.toNat + d.toNat
  return (ReleaseWords.word t, some (ReleaseWords.word (t / 2^64)))

private theorem input_eq (p : Pins n) (f : Frame n) (i : Fin 4) (fit : fits p f i) :
    ValueNumber.decode ((input i).eval (assign f (ports p))) = operand p f i := by
  have values : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases values with rfl|rfl|rfl|rfl <;>
    exact ValueNumber.result_eq 8 _ _ _ fit

theorem compute_eq (accumulate : Bool) (p : Pins n) (src : Layout n frame)
    (scratch : Layout (circuit accumulate).size frame) (out : Layout PacketWidth frame)
    (f : Frame frame) (fit : ∀ i, i.val<2 ∨ accumulate=true → fits p (src.get f) i)
    (apart : before src scratch) (off : before scratch out) :
    ∃ g, run (compute accumulate p src scratch out) f = some g ∧
      ValueALU.packet (bits (out.get g)) = result accumulate (operand p (src.get f)) ∧
      ValueALU.livePacket (bits (out.get g)) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → g j = f j := by
  let env := assign (src.get f) (ports p)
  obtain ⟨g,ran,observed,rest⟩ := Circuit.call_eq (expression accumulate) src scratch out
    (wire (ports p)) f env apart off (wire_eq _ _)
  refine ⟨g,ran,?_,?_,rest⟩
  all_goals
    have eq : bits (out.get g) = (expression accumulate).eval env :=
      BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (observed ⟨i,hi⟩)
    rw [eq,expression]
  · rw [ValueALU.mulAddPacket_eq]
    unfold env
    rw [input_eq _ _ _ (fit 0 (.inl (by decide))),input_eq _ _ _ (fit 1 (.inl (by decide)))]
    cases accumulate
    · have zero : ValueNumber.decode (BitVec.ofNat 65 (2^64)) = some 0 := by decide +kernel
      simp only [Bool.false_eq_true,if_false,BVExpr.eval_const,zero,result]
    · simp only [if_true,input_eq _ _ _ (fit 2 (.inr rfl)),input_eq _ _ _ (fit 3 (.inr rfl))]
      rfl
  · apply ValueALU.mulAddPacket_live

end RegScript.NanoBase.OperandFrame.ProductALU
