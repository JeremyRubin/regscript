import RegScript.Nano.Operand.ALU
import RegScript.Nano.Operand.ReadProof

set_option maxRecDepth 4096

namespace RegScript.NanoBase.ArithmeticFrame
open OperandFrame CandidateProbe

structure Inputs (n cells : Nat) where
  op : BytePins n
  left : OperandFrame.Inputs n cells
  right : OperandFrame.Inputs n cells

abbrev Args n := n+TransferWidth+TransferWidth
/-- Frame arithmetic uses the gate count without unfolding the ALU graph
while Lean checks the separation of adjacent regions. -/
private def wordGateCount := (ValueALU.circuit 8 8).size

private opaque gateCount (nx ny : Nat) : {k : Nat // k = (ValueALU.circuit nx ny).size} :=
  if hx : nx=8 then
    if hy : ny=8 then ⟨wordGateCount,by rw [hx,hy];rfl⟩ else ⟨_,rfl⟩
  else ⟨_,rfl⟩

abbrev Size n nx ny := Args n+PacketWidth+(gateCount nx ny).val

def state : Layout n (Size n nx ny) := .slice 0 (by unfold Size Args; omega)
def first : Layout TransferWidth (Size n nx ny) := .slice n (by unfold Size Args; omega)
def second : Layout TransferWidth (Size n nx ny) := .slice (n+TransferWidth) (by unfold Size Args; omega)
def args : Layout (Args n) (Size n nx ny) := .slice 0 (by unfold Size; omega)
def packet : Layout PacketWidth (Size n nx ny) := .slice (Args n) (by unfold Size; omega)
def scratch : Layout (ValueALU.circuit nx ny).size (Size n nx ny) := .slice (Args n+PacketWidth) (by unfold Size; rw [(gateCount nx ny).property]; exact Nat.le_refl _)

def liftPin (i : Fin n) : Fin (Args n) := ⟨i.val,by have := i.isLt; unfold Args; omega⟩
def pins (p : Inputs n cells) : ALUPins (Args n) where
  op := liftPin ∘ p.op
  sx := liftPin ∘ p.left.selector
  sy := liftPin ∘ p.right.selector
  x i := ⟨n+i.val,by have h := i.isLt; unfold Args TransferWidth; omega⟩
  y i := ⟨n+TransferWidth+i.val,by have h := i.isLt; unfold Args TransferWidth; omega⟩

/-- All selectors see the same live register file. Their values and debit
words survive the arithmetic call and can be charged before publishing. -/
def body (nx ny : Nat) (p : Inputs n cells) : Body (Size n nx ny) :=
  .seq (pair p.left p.right state first second)
    (compute nx ny (pins p) args scratch packet)

def observe (f : Frame (Size n nx ny)) :=
  (state.get f, cost (first (n:=n)) f,cost (second (n:=n)) f,ValueALU.packet (bits ((packet (n:=n)).get f)))

def outcome (p : Inputs n cells) (f : Frame n) (x y : Transfer n) :=
  (f,x.2.toNat,y.2.toNat,ValueALU.reference (octet f p.op) (octet f p.left.selector)
    (octet f p.right.selector) (rowValue f x.1) (rowValue f y.1))

def inputs (p : Inputs n cells) (s : Frame n) := do
  let x ← selected p.left s
  let y ← selected p.right s
  return (x,y)

def result (p : Inputs n cells) (f : Frame n) := do
  let (x,y) ← inputs p f
  return outcome p f x y

end RegScript.NanoBase.ArithmeticFrame
