import RegScript.Nano.Batch.Bank
import RegScript.Nano.Meter.MeterViews

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open OperandFrame PresentedWalk

theorem meterViews (s : PresentedFrame.Shape) (bs cs w : Nat) (f g : Frame (size s bs cs w))
    (fixed : MeterViews.Stable s bs cs w f g) :
    let p := batchPorts s bs cs w
    ∀ c:BankCell bs cs,(c.row p).get g=(c.row p).get f := by
  intro p
  intro c
  rw [BankCell.row,Layout.inside_get,Layout.inside_get]
  funext j
  let slots := (StoreFrame.bank c.bank cs).slots c.age
  simp only [Layout.get] at *
  apply MeterViews.storeBit (s:=s) (bs:=bs) (cs:=cs) (w:=w) fixed (slots.pin j)
  cases z : (StoreFrame.counters bs cs).localPin (slots.pin j) with
  | none => rfl
  | some bit =>
    have equal := (StoreFrame.counters bs cs).pin_read _ _ z
    have nocopy := (StoreFrame.counter_free c.bank cs ⟨bit.val,by have := bit.isLt;omega⟩).2.2 c.age
    change slots.localPin _=none at nocopy
    rw [StoreFrame.counterResult_pin,equal,slots.read_pin] at nocopy
    contradiction

end RegScript.NanoBase.WalkBatch
