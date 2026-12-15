import RegScript.NanoRecordLayout
import RegScript.NanoUlebSelect
import RegScript.NanoOrdinaryFrame

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame OrdinaryRow

def decode : Nat → Option Op
  | 0x0b => some .size | 0x15 => some .move
  | 0x25 => some (.bytes .xor) | 0x26 => some (.bytes .and) | 0x27 => some (.bytes .or)
  | 0x28 => some (.bytes .invert) | 0x29 => some (.bytes .reverse) | _ => none

/-- Unary and binary leaves reuse the same scratch pins. -/
private def capacity := max (OrdinaryFrame.width .move) (max (OrdinaryFrame.width .size)
  (max (OrdinaryFrame.width (.bytes .xor)) (max (OrdinaryFrame.width (.bytes .and))
  (max (OrdinaryFrame.width (.bytes .or)) (max (OrdinaryFrame.width (.bytes .invert)) (OrdinaryFrame.width (.bytes .reverse)))))))

private opaque room : {n : Nat // n=capacity} := ⟨_,rfl⟩
def width := room.val

private theorem fits (op : Op) : OrdinaryFrame.width op≤width := by
  rw [width,room.property]
  cases op with
  | move => exact Nat.le_max_left ..
  | size => exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  | bytes k => cases k <;> unfold capacity <;> omega

structure Layouts (n m bs cs storeSize workSize : Nat) where
  source : Layout n m
  wire : UlebSelect.BytePins n
  store : Layout storeSize m
  temp : Layout workSize m

abbrev Ports (n m bs cs : Nat) := Layouts n m bs cs (StoreFrame.size bs cs) width

private def load (p : Ports n m bs cs) (slot : Fin 16) (pc : Nat) :=
  p.source.load (p.store.inside (StoreFrame.instructionLayout bs cs slot))
    (fun i => .pin (p.wire pc i)) (List.finRange 8)

private def prepare (p : Ports n m bs cs) (op : Op) (h : UInt8) (pc : Nat) :=
  (load p 1 (pc+2)).seq ((if binary op then load p 2 (pc+3) else .skip).seq
    ((p.store.inside (StoreFrame.instructionLayout bs cs 3)).link
      (Product.constant (fun i => (h.toNat%16).testBit i.val))))

private def selected (op : Op) (temp : Layout width m) : Layout (OrdinaryFrame.width op) m :=
  temp.inside (.slice 0 (by simpa using fits op))

/-- The policy byte selects the row operation and the header nibble
selects its destination. Unary operations read exactly one selector. -/
def body (p : Ports n m bs cs) (short : 8≤bs)
    (op : Op) (h : UInt8) (pc len : Nat) : Body m :=
  if len=(if binary op then 4 else 3) then
    (prepare p op h pc).seq (OrdinaryFrame.body op bs cs short p.store (selected op p.temp))
  else .reject

theorem body_eq (p : Ports n m bs cs) (short : 8≤bs)
    (op : Op) (h : UInt8) (pc len : Nat) (f : Frame m) :
    run (body p short op h pc len) f =
      if len=(if binary op then 4 else 3) then
        (run (prepare p op h pc) f).bind (run (OrdinaryFrame.body op bs cs short p.store (selected op p.temp)))
      else none := by
  by_cases fits : len=(if binary op then 4 else 3) <;> simp only [body,fits,if_true,if_false,run]

def dispatch (p : Ports n m bs cs) (short : 8≤bs)
    (next : UInt8 → Nat → Nat → Body m) (h : UInt8) (pc len : Nat) : Body m :=
  if h.toNat/16=11 then select (byteBits (fun i => p.source.pin (p.wire (pc+1) i))) 0
    (fun k => match decode k with | some op => body p short op h pc len | none => next h pc len)
  else next h pc len

theorem dispatch_eq (p : Ports n m bs cs) (short : 8≤bs)
    (next : UInt8 → Nat → Nat → Body m) (h k : UInt8) (pc len : Nat) (f : Frame m)
    (kind : ∀ i, p.source.get f (p.wire (pc+1) i)=k.toBitVec.getLsbD i.val) :
    run (dispatch p short next h pc len) f =
      if h.toNat/16=11 then match decode k.toNat with
        | some op => run (body p short op h pc len) f | none => run (next h pc len) f
      else run (next h pc len) f := by
  unfold dispatch
  split
  · rw [select_byte (fun i => p.source.pin (p.wire (pc+1) i)) f k kind]
    cases decode k.toNat <;> rfl
  · rfl

end RegScript.NanoBase.WalkOrdinary
