import RegScript.Nano.Control.RecordLayout
import RegScript.Nano.Encoding.UlebSelect
import RegScript.Nano.Control.ControlBranch
import RegScript.Nano.Ordinary.Frame

set_option maxRecDepth 8192

namespace RegScript.NanoBase.WalkOrdinary
open OperandFrame OrdinaryRow

def decode : Nat → Option Op
  | 0x02 => some (.logic .equal)
  | 0x08 => some (.logic .and) | 0x09 => some (.logic .or) | 0x0a => some (.logic .not)
  | 0x13 => some .verify
  | 0x0b => some .size | 0x15 => some .move
  | 0x25 => some (.bytes .xor) | 0x26 => some (.bytes .and) | 0x27 => some (.bytes .or)
  | 0x28 => some (.bytes .invert) | 0x29 => some (.bytes .reverse) | _ => none

private def all : List Op := [.move,.size,.verify,.bytes .xor,.bytes .and,.bytes .or,.bytes .invert,.bytes .reverse,
  .logic .equal,.logic .not,.logic .and,.logic .or]

/-- Unary and binary leaves reuse the same scratch pins. -/
private def capacity := (all.map OrdinaryFrame.width).foldr max 0
private opaque room : {n : Nat // n=capacity} := ⟨_,rfl⟩
def width := room.val

private theorem lower (xs : List Nat) (n : Nat) (h : n∈xs) : n≤xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|rest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

private theorem fits (op : Op) : OrdinaryFrame.width op≤width := by
  rw [width,room.property]
  apply lower
  apply List.mem_map.mpr
  refine ⟨op,?_,rfl⟩
  cases op with
  | move | size | verify => simp [all]
  | bytes k => cases k <;> simp [all]
  | logic k => cases k <;> simp [all]

structure Layouts (n m bs cs storeSize workSize : Nat) where
  source : Layout n m
  wire : UlebSelect.BytePins n
  store : Layout storeSize m
  temp : Layout workSize m

abbrev Ports (n m bs cs : Nat) := Layouts n m bs cs (StoreFrame.size bs cs) width

def load (p : Ports n m bs cs) (slot : Fin 16) (pc : Nat) :=
  p.source.load (p.store.inside (StoreFrame.instructionLayout bs cs slot))
    (fun i => .pin (p.wire pc i)) (List.finRange 8)

def prepareAt (p : Ports n m bs cs) (op : Op) (h : UInt8) (first second : Nat) :=
  (load p 1 first).seq ((if binary op then load p 2 second else .skip).seq
    ((p.store.inside (StoreFrame.instructionLayout bs cs 3)).link
      (Product.constant (fun i => (h.toNat%16).testBit i.val))))

def prepare (p : Ports n m bs cs) (op : Op) (h : UInt8) (pc : Nat) :=
  prepareAt p op h (pc+2) (pc+3)

def selected (op : Op) (temp : Layout width m) : Layout (OrdinaryFrame.width op) m :=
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

private def rowPlan (p : Ports n m bs cs) (short : 8≤bs) (free : before p.store p.temp)
    (op : Op) (setup : Body m) : ControlBranch.Plan m :=
    let apart : before p.store (selected op p.temp) := by
      intro i;simp [selected,Layout.inside,free i]
    .seq (.action setup) (.checked
      ⟨fun _ => OrdinaryFrame.body op bs cs short p.store (selected op p.temp),
       OrdinaryFrame.execute op bs cs short p.store (selected op p.temp) apart,fun _ => rfl,none,by simp⟩)

/-- VERIFY carries a selector immediately after the header and has
no destination. The second operand slot is unused. -/
def verify (p : Ports n m bs cs) (short : 8≤bs) (free : before p.store p.temp)
    (pc len : Nat) : ControlBranch.Plan m :=
  if len=2 then rowPlan p short free .verify (prepareAt p .verify 0 (pc+1) 0)
  else .action .reject

/-- Dispatch already selected the policy byte. Evaluate the reached
gate program without expanding the routes of unrelated opcodes. -/
def plan (p : Ports n m bs cs) (short : 8≤bs) (free : before p.store p.temp)
    (op : Op) (h : UInt8) (pc len : Nat) : ControlBranch.Plan m :=
  if len=(if binary op then 4 else 3) then
    rowPlan p short free op (prepare p op h pc)
  else .action .reject

theorem plan_eq (p : Ports n m bs cs) (short : 8≤bs) (free : before p.store p.temp)
    (op : Op) (h : UInt8) (pc len : Nat) :
    ControlBranch.lower (plan p short free op h pc len) = body p short op h pc len := by
  by_cases fits : len=(if binary op then 4 else 3) <;> simp only [plan,rowPlan,body,fits,if_true,if_false,ControlBranch.lower]

end RegScript.NanoBase.WalkOrdinary
