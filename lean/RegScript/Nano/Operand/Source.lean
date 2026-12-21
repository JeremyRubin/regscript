import RegScript.Nano.Operand.Route
import RegScript.ReleaseMachine

namespace RegScript.NanoBase.OperandFrame
open BankProgram CandidateProbe

abbrev Width := BankProgram.bits 520
def live : Fin Width := ⟨0,by decide⟩
abbrev RowPins (n : Nat) := Fin Width → Fin n
abbrev RowSource (n : Nat) := Fin Width → Source n
abbrev Transfer (n : Nat) := RowSource n × UInt64

structure BankPins (n cells : Nat) where
  present : Fin n
  count : Fin 64 → Fin n
  values : Fin cells → RowPins n

structure Inputs (n cells : Nat) where
  selector : Fin 8 → Fin n
  ordinalPresent : Fin n
  ordinal : Fin 64 → Fin n
  register : Fin 15 → RowPins n
  bank : Fin 8 → BankPins n cells

def rowValue (f : Frame n) (row : RowSource n) : Bytes := decodeRow 520 fun i => (row i).read f

def fromPins (p : RowPins n) : RowSource n := fun i => .pin (p i)
def constant (xs : Bytes) : RowSource n := fun i => .literal (encodeValue 520 xs i)
def rowSize (p : RowPins n) : Fin 10 → Fin n := fun i => p ⟨1+i.val,by have := i.isLt; decide +revert⟩

theorem size_eq (f : Frame n) (p : RowPins n) :
    number f (rowSize p) = (rowValue f (fromPins p)).length := by
  let v := number f (rowSize p)
  have bound : v < 2^10 := (CandidateProbe.bits _).isLt
  simp only [rowValue,decodeRow,List.length_ofFn]
  rw [field_eq _ _ _ v,Nat.mod_eq_of_lt bound]
  intro i hi
  have fit : 1+i < bits 520 := by unfold BankProgram.bits; omega
  rw [dif_pos fit]; exact (number_bit f (rowSize p) ⟨i,hi⟩).symm

def ordinalRow (p : Fin 64 → Fin n) : RowSource n := fun i =>
  if h : 11 ≤ i.val ∧ i.val < 19 then .pin (p ⟨i.val-11,by omega⟩) else constant [0] i

theorem ordinal_eq (f : Frame n) (p : Fin 64 → Fin n) :
    rowValue f (ordinalRow p) = [(number f p).toUInt8] := by
  have val : (fun i => (ordinalRow p i).read f) = encodeValue 520 [(number f p).toUInt8] := by
    funext i
    by_cases payload : 11 ≤ i.val ∧ i.val < 19
    · have byte : (i.val-11)/8=0 := by omega
      have bit : (i.val-11)%8=i.val-11 := Nat.mod_eq_of_lt (by omega)
      simp only [ordinalRow,dif_pos payload,Source.read,encodeValue,
        if_neg (show i.val ≠ 0 by omega),if_neg (show ¬i.val≤10 by omega),byte,List.getElem?_cons_zero,
        Option.getD_some,bit]
      rw [←number_bit f p ⟨i.val-11,by omega⟩]
      change _ = ((number f p)%2^8).testBit (i.val-11)
      rw [Nat.testBit_mod_two_pow (number f p) 8 (i.val-11)]
      simp [show i.val-11 < 8 by omega]
    · simp only [ordinalRow,dif_neg payload,constant,Source.read,encodeValue,List.length_cons,List.length_nil]
      split
      · rfl
      · split
        · rfl
        · have off : (i.val-11)/8 ≥ 1 := by omega
          simp [List.getElem?_eq_none (show [(0:UInt8)].length ≤ (i.val-11)/8 by simpa using off),
            List.getElem?_eq_none (show [(number f p).toUInt8].length ≤ (i.val-11)/8 by simpa using off)]
  rw [rowValue,val,decode_encode _ _ (by simp) (by simp)]

def bankSlot (b : BankPins n cells) (age : Nat) : Route n (Transfer n) :=
  if h : age < cells then
    let val := b.values ⟨age,h⟩
    .branch (val live) (.index 10 (rowSize val) 1024 (fun len => .send (fromPins val,(VM.units len).toUInt64))) .reject
  else .reject

def bankSource (p : Inputs n cells) (id : Fin 8) (mode : Nat) : Route n (Transfer n) :=
  let b := p.bank id
  .branch b.present (if mode ≤ 5 then bankSlot b mode else
    .branch p.ordinalPresent (.index 64 b.count (cells+1) (fun count =>
      .index 64 p.ordinal count fun ordinal => bankSlot b (if mode=6 then ordinal else count-1-ordinal))) .reject) .reject

def selector (p : Inputs n cells) (i : Nat) : Route n (Transfer n) :=
  if reg : i < 15 then .send (fromPins (p.register ⟨i,reg⟩),0)
  else if 16≤i ∧ i<32 then .send (constant [(i-16).toUInt8],0)
  else if 32≤i ∧ i<48 then .send (constant (List.replicate (i-32) 0),0)
  else if i=48 then .branch p.ordinalPresent (.send (ordinalRow p.ordinal,0)) .reject
  else if ok : 64≤i ∧ i<128 then bankSource p ⟨(i-64)/8,by omega⟩ (i%8)
  else .reject

def transfer (q : Transfer n) (i : Fin (Width+64)) : Source n :=
  if h : i.val < Width then q.1 ⟨i.val,h⟩ else .literal (q.2.toNat.testBit (i.val-Width))

def source (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame) : Body frame :=
  (Route.index 8 p.selector 256 (selector p)).body src (fun q => src.load out (transfer q) (List.finRange _))

theorem source_eq (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame) (f : Frame frame)
    (apart : ∀ i, out.localPin (src.pin i) = none) :
    run (source p src out) f = ((selector p (number (src.get f) p.selector)).eval (src.get f)).map
      (fun q => out.put f fun i => (transfer q i).read (src.get f)) := by
  rw [source,Route.body_eq,Route.eval,if_pos (show number (src.get f) p.selector < 256 from (CandidateProbe.bits _).isLt)]
  cases (selector p (number (src.get f) p.selector)).eval (src.get f) <;> simp [Layout.load_all _ _ apart]

end RegScript.NanoBase.OperandFrame
