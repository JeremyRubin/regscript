import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.Bank.Codec

namespace RegScript.NanoBase.OperandFrame
open CandidateProbe BankProgram

/-- A bounded dispatch tree only reads its caller's pins. A leaf calls
the selected transfer on the untouched frame. -/
inductive Route (n : Nat) (α : Type) where
  | reject
  | send (x : α)
  | branch (pin : Fin n) (yes no : Route n α)
  | index (w : Nat) (pins : Fin w → Fin n) (bound : Nat) (next : Nat → Route n α)

def number (f : Frame n) (pins : Fin w → Fin n) := (bits (fun i => f (pins i))).toNat

theorem number_bit (f : Frame n) (pins : Fin w → Fin n) (i : Fin w) :
    (number f pins).testBit i.val = f (pins i) := bits_at _ i

theorem number_of (f : Frame n) (pins : Fin w → Fin n) (v : Nat)
    (fits : v < 2^w) (value : ∀ i, f (pins i) = v.testBit i.val) : number f pins = v := by
  have eq : bits (fun i => f (pins i)) = BitVec.ofNat w v := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [bits_at _ ⟨j,hj⟩,value,BitVec.getLsbD_ofNat]; simp [hj]
  rw [number,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]

private def pinsMSB (src : Layout n frame) (wire : Fin w → Fin n) := (List.finRange w).reverse.map fun i => src.pin (wire i)

private theorem address_eq (src : Layout n frame) (wire : Fin w → Fin n) (f : Frame frame) :
    address (pinsMSB src wire) 0 f = number (src.get f) wire := by
  let v := number (src.get f) wire
  have size : v < 2^w := (bits (fun i => f (src.pin (wire i)))).isLt
  have ids : (List.finRange w).reverse.map Fin.val = (List.range w).reverse := by
    rw [List.map_reverse]; congr 1; apply List.ext_getElem <;> simp
  have equation := readRange v w 0
  rw [←ids,List.foldl_map] at equation
  simp only [address,pinsMSB,List.foldl_map]
  simpa only [number_bit,v,Layout.get,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt size] using equation

def Route.eval (f : Frame n) : Route n α → Option α
  | .reject => none
  | .send x => some x
  | .branch b y no => if f b then y.eval f else no.eval f
  | .index _ pins cap next => let v := number f pins; if v < cap then (next v).eval f else none

def Route.body (src : Layout n frame) (done_ : α → Body frame) : Route n α → Body frame
  | .reject => .reject
  | .send x => done_ x
  | .branch b y no => .branch (src.pin b) (y.body src done_) (no.body src done_)
  | .index _ pins cap next => Compile.selectRows cap (fun i => (next i).body src done_) (pinsMSB src pins) 0

theorem Route.body_eq (p : Route n α) (src : Layout n frame) (done_ : α → Body frame) (f : Frame frame) :
    run (p.body src done_) f = (p.eval (src.get f)).bind (fun x => run (done_ x) f) := by
  induction p with
  | reject => rfl
  | send => rfl
  | branch b y no iy inn => cases bit : f (src.pin b) <;> simp [body,run,eval,Layout.get,bit,iy,inn]
  | index w pins cap next ih =>
    rw [body,Compile.selectRows_eq,address_eq,eval]; split
    · exact ih _
    · rfl

end RegScript.NanoBase.OperandFrame
