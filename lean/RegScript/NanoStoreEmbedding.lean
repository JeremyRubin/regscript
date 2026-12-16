import RegScript.NanoMachineStore

namespace RegScript.NanoBase.OperandFrame

/-- Relocate a persistent machine's contiguous regions into a caller
that has its own operand buffers and execution scratch. -/
def embedding (outer : Layout n frame) (inner : Layout m n) : Layout m frame where
  pin := outer.pin ∘ inner.pin
  localPin j := (outer.localPin j).bind inner.localPin
  read_pin i := by simp [outer.read_pin,inner.read_pin]
  pin_read j i h := by
    cases k : outer.localPin j with
    | none => simp [k] at h
    | some k =>
      simp only [k,Option.bind_some] at h
      exact (congrArg outer.pin (inner.pin_read _ _ h)).trans (outer.pin_read j _ k)

theorem embedding_get (outer : Layout n frame) (inner : Layout m n) (f : Frame frame) :
    (embedding outer inner).get f = inner.get (outer.get f) := rfl

theorem embedding_before (outer : Layout n frame) (a : Layout k n) (b : Layout m n) (apart : before a b) :
    before (embedding outer a) (embedding outer b) := by
  intro i; simp [embedding,outer.read_pin,apart i]

theorem outside_embedding (outer : Layout n frame) (inner : Layout m n) (r : Layout k frame) (apart : before r outer) :
    before r (embedding outer inner) := by intro i; simp [embedding,apart i]

def BankRegion.embed (b : BankRegion n cells) (outer : Layout n frame) : BankRegion frame cells where
  present := outer.pin b.present
  variableWidth := outer.pin b.variableWidth
  width := outer.pin ∘ b.width
  capacity := outer.pin ∘ b.capacity
  count := embedding outer b.count
  slots i := embedding outer (b.slots i)

def MachineStore.embed (s : MachineStore n banks cells) (outer : Layout n frame) : MachineStore frame banks cells :=
  ⟨fun i => embedding outer (s.register i),fun i => (s.bank i).embed outer⟩

theorem StoreHolds.embed {s : MachineStore n banks cells} (outer : Layout n frame) (f : Frame frame)
    (h : StoreHolds s (outer.get f) st) : StoreHolds (s.embed outer) f st where
  reg := h.reg
  installed := h.installed
  count := h.count
  capacity := h.capacity
  width := h.width
  variableWidth := h.variableWidth
  room := h.room
  occupied := h.occupied
  value := h.value

end RegScript.NanoBase.OperandFrame
