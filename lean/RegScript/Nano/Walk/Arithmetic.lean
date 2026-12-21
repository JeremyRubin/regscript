import RegScript.Nano.Meter.MeteredCall
import RegScript.Nano.Control.RecordLayout
import RegScript.Nano.Encoding.UlebSelect

namespace RegScript.NanoBase.WalkArithmetic
open ArithmeticCall OperandFrame

def machine (block : Layout (MeteredCall.Size bs cs false) m) : Layout (StoreFrame.size bs cs) m :=
  (block.inside MeteredArithmetic.caller).inside ArithmeticFrame.state

private def byte (v : UInt8) (i : Fin 8) : Source n := .literal (v.toBitVec.getLsbD i.val)

def lane (wire : UlebSelect.BytePins n) (h k : UInt8) (pc : Nat) (i : Fin 40) : Source n :=
  let col : Fin 8 := ⟨i.val%8,by omega⟩
  match i.val/8 with
  | 0 => byte k col
  | 1 => .pin (wire (pc+(if k=32 then 3 else 2)) col)
  | 2 => .pin (wire (pc+(if k=32 then 4 else 3)) col)
  | 3 => byte ((h.toNat%16).toUInt8) col
  | _ => if k=32 then .pin (wire (pc+2) col) else .literal false

def prepare (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (h k : UInt8) (pc : Nat) : Body m :=
  src.load ((machine block).inside (StoreFrame.argumentLayout bs cs)) (lane wire h k pc) (List.finRange 40)

theorem prepare_eq (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (h k : UInt8) (pc : Nat) (f : Frame m)
    (apart : ∀ i, ((machine block).inside (StoreFrame.argumentLayout bs cs)).localPin (src.pin i)=none) :
    run (prepare src wire block h k pc) f =
      some (((machine block).inside (StoreFrame.argumentLayout bs cs)).put f (fun i => (lane wire h k pc i).read (src.get f))) :=
  Layout.load_all _ _ apart _ _

def upper (pins : Fin 8 → Fin m) (i : Nat) (next : Body m) : Body m :=
  if h : i<8 then .branch (pins ⟨i,h⟩) .reject (upper pins (i+1) next) else next
termination_by 8-i

theorem upper_eq (pins : Fin 8 → Fin m) (i : Nat) (next : Body m) (f : Frame m) :
    run (upper pins i next) f=if ∀ j : Fin 8,i≤j.val → f (pins j)=false then run next f else none := by
  rw [upper]
  split
  · rename_i fit
    have admit : (∀ j : Fin 8,i≤j.val → f (pins j)=false) ↔
        f (pins ⟨i,fit⟩)=false ∧ ∀ j : Fin 8,i+1≤j.val → f (pins j)=false := by
      constructor
      · intro h;exact ⟨h _ (Nat.le_refl _),fun j g => h j (by omega)⟩
      · rintro ⟨here,later⟩ j hj
        by_cases same : j.val=i
        · exact (Fin.ext same : j=⟨i,fit⟩) ▸ here
        · exact later j (by omega)
    simp only [run,admit]
    cases f (pins ⟨i,fit⟩) <;> simp [upper_eq pins (i+1) next f]
  · rename_i fit
    exact (if_pos (fun j h => False.elim (by have := j.isLt;omega))).symm
termination_by 8-i
decreasing_by omega

/-- Arithmetic leaves consume the exact wire format, including MUL's
extra destination before the two selectors. An out-of-range upper
destination must reject before entering the ALU arm. -/
def body (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (h k : UInt8) (pc len : Nat) : Body m :=
  let run := (prepare src wire block h k pc).seq (block.link (MeteredCall.window bs cs short false))
  if k=32 then if len=5 then upper (fun i => src.pin (wire (pc+2) i)) 4 run else .reject
  else if len=4 then run else .reject

abbrev handles (k : Nat) := k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=32

def dispatch (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (next : UInt8 → Nat → Nat → Body m) (h : UInt8) (pc len : Nat) : Body m :=
  if h.toNat/16=11 then select (byteBits (fun i => src.pin (wire (pc+1) i))) 0
    (fun k => if k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=32 then body src wire block short h k.toUInt8 pc len else next h pc len)
  else next h pc len

theorem dispatch_eq (src : Layout n m) (wire : UlebSelect.BytePins n) (block : Layout (MeteredCall.Size bs cs false) m)
    (short : 8≤bs) (next : UInt8 → Nat → Nat → Body m) (h k : UInt8) (pc len : Nat) (f : Frame m)
    (kind : ∀ i, src.get f (wire (pc+1) i)=k.toBitVec.getLsbD i.val) :
    run (dispatch src wire block short next h pc len) f =
      if h.toNat/16=11 ∧ handles k.toNat then run (body src wire block short h k pc len) f else run (next h pc len) f := by
  by_cases fam : h.toNat/16=11
  · simp only [dispatch,fam,if_true,true_and]
    rw [select_byte (fun i => src.pin (wire (pc+1) i)) f k kind]
    by_cases supported : k.toNat=4 ∨ k.toNat=5 ∨ k.toNat=6 ∨ k.toNat=7 ∨ k.toNat=32 <;> simp [handles,supported]
  · simp [dispatch,fam]

end RegScript.NanoBase.WalkArithmetic
