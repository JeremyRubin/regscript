import RegScript.Wire
import RegScript.Timelocks

namespace RegScript.Wire

-- Select absolute height or absolute time on separate IF arms. Repeating the
-- body can select both units on a single path through the expanded program.
private def lockChoice : Bytes := [0xb0,0x14,0,3,3, 0xb0,0x11,0, 0xb0,0x1c,0]
example : Proof.CompatibleTimelocks lockChoice := ⟨rfl, rfl⟩
example : ¬ Proof.CompatibleTimelocks ([0x50,2,11] ++ lockChoice) := fun h => Bool.noConfusion h.1

-- Absolute height and relative time read different transaction fields.
example : Proof.CompatibleTimelocks [0xb0,0x11,0, 0xb0,0x1d,0] := ⟨rfl, rfl⟩
example : ¬ Proof.CompatibleTimelocks [0xb0,0x12,0, 0xb0,0x1d,0] := fun h => Bool.noConfusion h.2

/-- The scan outcomes from the register-script.md conformance table. The
program result means execution is required, including for a failing VERIFY. -/
private def scanClass (wire : Bytes) : Nat :=
  match scan wire with
  | .malformed => 0
  | .success => 1
  | .program _ => 2

example : ([
    ([0xb0,0x14,0x11,3,1,0xb0,0x13,0x20,0xf0], 1),
    ([0xb0,0,1,0xf0,0xb0,0x13,0x20], 2),
    ([0xb0,0,2,0xf0], 0), ([0xf0,0xb0,0,2], 1),
    ([0xbf,0x10], 1), ([0xbf,0x21], 1), ([0xbf,0x20], 0), ([0xbf,0x23], 1),
    ([0xb0,0x23,0,2], 1), ([0xb0,0x23,0,0xfd,2,0,0xf0], 0),
    ([0xbf,0x25,0x10], 0), ([0xb0,0x25,0x11,0x13,0xc0,0xff,1,2], 2),
    ([0xb0,0x1b], 0), ([0xb0,0x1b,0xfe], 0), ([0xb0,0x1b,0xfe,0xf0], 2),
    ([0xb1,0x1b], 1), ([0xb0,0x2a], 1),
    ([0xb0,0x14,0x20,3,0,0xb0,0x1b,0xfe,0xf0], 0),
    ([0xbf], 0), ([0x5f], 1), ([0xb1,0x13], 1), ([0xb0,0x1e,0x80,0xb0,0x13,0x20], 2)
  ] : List (Bytes × Nat)).all (fun (wire, c) => scanClass wire == c) = true := by decide

-- Both lengths must fit before the marker in the first arm can be seen.
example : scan [0xb0,0x14,0x11,1,1,0xf0] = .malformed := rfl
-- An incomplete instruction in the second arm is never examined after the marker.
example : scan [0xb0,0x14,0x11,1,1,0xf0,0xb0] = .success := rfl

private def nest (branch : Bool) : Nat → Bytes
  | 0 => [0xf0]
  | n+1 =>
    let body := nest branch n
    let size := UInt8.ofNat body.length
    (if branch then [0xb0,0x14,0x11,0,size] else [0x50,0,size]) ++ body

set_option maxRecDepth 4096 in
example : scan (nest true 32) = .success := rfl
set_option maxRecDepth 4096 in
example : scan (nest true 33) = .malformed := rfl
example : scan (nest false 4) = .success := rfl
example : scan (nest false 5) = .malformed := rfl

end RegScript.Wire
