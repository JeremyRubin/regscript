import RegScript.Nano.Base

/-! Lower dynamic dispatch and addressed storage to fixed-register NanoBase
branches. Address registers are read high bit first. A leaf can reject a
hole in the table, or alias an address register on a successful write. -/
namespace RegScript.NanoBase

def address (bits : List (Fin n)) (base : Nat) (s : Frame n) : Nat :=
  bits.foldl (fun p r => 2*p + (s r).toNat) base

def select (bits : List (Fin n)) (base : Nat) (entry : Nat → Body n) : Body n :=
  match bits with
  | [] => entry base
  | r :: rest => .branch r (select rest (2*base+1) entry) (select rest (2*base) entry)

/-- Only the selected leaf executes. This holds for arbitrary leaf
programs, including failure, destructive updates and bounded loops. -/
theorem select_eq (bits : List (Fin n)) (p : Nat) (entry : Nat → Body n) (s : Frame n) :
    run (select bits p entry) s = run (entry (address bits p s)) s := by
  induction bits generalizing p with
  | nil => rfl
  | cons r rest ih =>
    cases h : s r <;> simp [select, run, address, h, ih]

/-- Read an instruction byte held in eight bit registers, MSB first.
The byte can be any value and different headers can share a handler. -/
def byteBits (register : Fin 8 → Fin n) :=
  (List.finRange 8).reverse.map register

theorem select_byte (register : Fin 8 → Fin n) (s : Frame n) (b : UInt8)
    (encoded : ∀ i, s (register i) = b.toBitVec.getLsbD i) (entry : Nat → Body n) :
    run (select (byteBits register) 0 entry) s = run (entry b.toNat) s := by
  have decodes : ∀ x : Fin 256, (List.finRange 8).reverse.foldl
      (fun acc (i : Fin 8) => 2*acc + (x.val.toUInt8.toBitVec.getLsbD i).toNat) 0 = x.val := by
    decide +kernel
  rw [select_eq]
  have val := decodes b.toFin
  change (List.finRange 8).reverse.foldl _ 0 = b.toNat at val
  have same : b.toFin.val.toUInt8 = b := by simp
  simp only [same] at val
  simpa only [address, byteBits, List.foldl_map, encoded] using congrArg (fun i => run (entry i) s) val

def copyBit (dst src : Fin n) : Body n :=
  .branch src (.literal dst true) (.literal dst false)

def loadBit (bits : List (Fin n)) (cell : Nat → Option (Fin n)) (dst : Fin n) :=
  select bits 0 fun i => ((cell i).map (copyBit dst)).getD .reject

def storeBit (bits : List (Fin n)) (cell : Nat → Option (Fin n)) (src : Fin n) :=
  select bits 0 fun i => ((cell i).map (fun dst => copyBit dst src)).getD .reject

theorem copyBit_eq (dst src : Fin n) (s : Frame n) :
    run (copyBit dst src) s = some (fun i => if i = dst then s src else s i) := by
  cases h : s src <;> simp [copyBit, run, h]

theorem loadBit_eq (bits : List (Fin n)) (cell : Nat → Option (Fin n)) (dst : Fin n) (s : Frame n) :
    run (loadBit bits cell dst) s =
      (cell (address bits 0 s)).map (fun src i => if i = dst then s src else s i) := by
  unfold loadBit
  rw [select_eq]
  cases cell (address bits 0 s) <;> simp [copyBit_eq, run]

theorem storeBit_eq (bits : List (Fin n)) (cell : Nat → Option (Fin n)) (src : Fin n) (s : Frame n) :
    run (storeBit bits cell src) s =
      (cell (address bits 0 s)).map (fun dst i => if i = dst then s src else s i) := by
  unfold storeBit
  rw [select_eq]
  cases cell (address bits 0 s) <;> simp [copyBit_eq, run]

end RegScript.NanoBase
