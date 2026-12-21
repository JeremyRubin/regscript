import RegScript.RV64
import RegScript.RVImage

/-! Symbolic memory effects of the five stages. The reader's data,
length and position are the three consecutive 64-bit fields. -/
namespace RegScript.RVUleb
open RV64

variable (m : Alu)

def reject : Trace := .ret (m.plus 0 0)
def success (out value : Nat) : Trace :=
  .write 4 (m.plus out 0) (m.low value) (.ret (m.plus 0 1))

def finish (out b value : Nat) : Trace :=
  if b ≠ 0 then success m out value else reject m

/-- The store to pos precedes the digit read, even on failure. -/
def take (reader data pos next : Nat) (k : Nat → Trace) : Trace :=
  .write 8 (m.plus reader 16) next (.read 1 (m.plus (m.plus data pos) 0) k)

def digit (b shift acc : Nat) :=
  m.join (m.left (m.mask b 127) shift) acc

def effects (reader out : Nat) : Trace :=
  .read 8 (m.plus reader 8) fun len =>
  .read 8 (m.plus reader 16) fun pos =>
  if pos ≠ len then
    .read 8 (m.plus reader 0) fun data =>
    take m reader data pos (m.plus pos 1) fun a =>
    let v := m.mask (m.signed 8 a) 127
    if m.signedKey (m.signed 8 a) < m.signedKey 0 then
      if m.plus pos 1 = len then reject m else
      take m reader data (m.plus pos 1) (m.plus pos 2) fun b =>
      let v := digit m b 7 v
      if m.signedKey (m.left b 56) < m.signedKey 0 then
        if m.plus pos 2 = len then reject m else
        take m reader data (m.plus pos 2) (m.plus pos 3) fun c =>
        let v := digit m c 14 v
        if m.signedKey (m.left c 56) ≥ m.signedKey 0 then finish m out c v else
        if m.plus pos 3 = len then reject m else
        take m reader data (m.plus pos 3) (m.plus pos 4) fun d =>
        let v := digit m d 21 v
        if m.signedKey (m.left d 56) ≥ m.signedKey 0 then finish m out d v else
        if m.plus pos 4 = len then reject m else
        take m reader data (m.plus pos 4) (m.plus pos 5) fun e =>
        if m.plus 0 15 < e then reject m else
        finish m out e (m.join (m.left e 28) v)
      else finish m out b v
    else success m out v
  else reject m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem execute (regs : Registers) :
    run m (load ulebBytes 0) 54 0 regs = effects m (regs 10) (regs 11) := by rfl

end RegScript.RVUleb
