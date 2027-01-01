import RegScript.ReleaseShadow
import RegScript.Extensions.Instructions
import RegScript.ReleaseControl.Admission
import RegScript.ReleaseBatch.Progress

namespace RegScript.ReleaseCalls
open ReleaseControl

/-- The called ID selects which register values survive. Every other
piece of state, including the budget and cursors, comes from the callee. -/
theorem restore_register (host : ReleaseMachine.Host) (mask : Nat)
    (saved result : ReleaseMachine.State) (r : Register) :
    ((ReleaseInterpreter.effects host).restore mask saved result).registers r =
      if mask.testBit r.val then result.registers r else saved.registers r := rfl

theorem restore_state (host : ReleaseMachine.Host) (mask : Nat)
    (saved result : ReleaseMachine.State) :
    let returned := (ReleaseInterpreter.effects host).restore mask saved result
    {returned with registers := result.registers} = result := rfl

/-- Changing only the caller ID of an aliased stored body does not change
the marker test. The target's signature remains indexed by its own ID. -/
theorem alias_marker (d : Directory) (a b target : Nat)
    (same : d.starts.2[a]? = d.starts.2[b]?) :
    callMarker d d.starts.2[a]? target = callMarker d d.starts.2[b]? target := by
  rw [same]

theorem marker_iff (d : Directory) (start id target : Nat)
    (found : d.starts.2[id]? = some target) :
    callMarker d (some start) id = true ↔ start ≤ target := by
  simp [callMarker, found]

theorem call_descends {d : Directory} {start loops : Nat} {tail rest : Bytes}
    {h : UInt8} {dir : Direct}
    (ok : frame d (some start) loops h tail = some (.special (.call dir) rest))
    (target : Nat) (found : d.starts.2[dir.target.id]? = some target) : target < start := by
  have clear := (call_wire ok).2.1
  exact Nat.lt_of_not_le fun later => by
    have marker := (marker_iff d start dir.target.id target found).mpr later
    rw [clear] at marker
    contradiction

theorem batch_descends {d : Directory} {start : Nat} {tail rest : Bytes}
    {b : ReleaseBatch.Batch}
    (ok : ReleaseBatch.read (arities d) d.cursorBanks (callMarker d (some start)) tail =
      some (.parsed b rest)) (c : ReleaseBatch.Call) (member : c ∈ b.records)
    (target : Nat) (found : d.starts.2[c.id]? = some target) : target < start := by
  have clear := ReleaseBatch.records_clear (ReleaseBatch.read_records ok).2.2.2 c member
  exact Nat.lt_of_not_le fun later => by
    have marker := (marker_iff d start c.id target found).mpr later
    rw [clear] at marker
    contradiction

/-- Each grouped call uses exactly the enclosing ordinals and branch depth. -/
theorem batch_context (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs : Nat) :
    (callEffects e call ords ifs).call = call ords ifs := rfl

private def host : ReleaseMachine.Host where
  program := []
  context := ⟨id,id,id,fun _ _ _ _ => false,fun _ _ => none,0,0,2⟩
  schnorr := fun _ _ _ _ => none

private def context : Extensions.TxGet.Context :=
  let tx : Host.Tx := ⟨2, 0, [⟨Vector.replicate 32 0, 0, ⟨1, [0x51]⟩, 0⟩], []⟩
  ⟨tx, ⟨0, by decide⟩, false, fun _ => none⟩

private def receipt (code : Bytes) (budget : Nat := 100) :=
  (Extensions.run context host code [] budget).map fun s =>
    (s.dispatched, budget - s.remaining, s.registers 0, s.registers 1)

/- The first argument replaces r0. The alias returns only the copy in r1. -/
#guard receipt [0x10,0x30,0x0f,0xf1,2,0,0x61,1,0,0x20,1,1,0x5e,1,0,1,2] ==
  some (3,8,[1],[2])

/- A nested call shares the working set, including the high result bit. -/
#guard (receipt [0x10,0x60,0x2f,0xf0,0,0x40,0x6e,1,1,0x61,1,0x12,
  0x5c,0,0x21,1,1,0x5e,1,0xce,0x11,0xc1,0x11]).isSome

/- A grouped record does not supply an ordinal. A surrounding loop does. -/
#guard (receipt [8,0x30,0x60,1,0x30,0x5d,0,0xff]).isNone
#guard receipt [8,0x30,0x60,1,0x30,0x50,1,3,0x5d,0,0xff] == some (7,9,[1],[])
#guard (receipt [8,0x30,0x60,1,0x30,0x50,1,3,0x5d,0,0xff] 8).isNone

/- A complete self-call ends the scan before the terminator. An incomplete
record, an empty batch and a nested RESTORE fail even in unused code. -/
#guard receipt [8,0x20,0x5d,0,0x52,0x20] == some (0,1,[],[])
#guard (receipt [8,0x41,0x5c,0,0,1,0xf0]).isNone
#guard (receipt [8,0x20,0x52,0x11,0x5d,0xff]).isNone
#guard (receipt [0x10,0x20,0x20,0x52,0x11,0x5e,0,0xf0]).isNone

/- All 255 cursor ages fit beside a full arena. Entry pays only the
one explicit memory descriptor. Reading through c254 starts at age zero. -/
#guard receipt [1,0x81,0xf0,0x3f,0xc0,0xde,0x1f] 1 == some (0,1,[],[])
#guard receipt [1,0x81,0xf0,0x3f,1,0xb0,0x40,0xf8,0xfe,3,0] 3 == some (1,3,[0],[])

/- RESTORE loads its argument at age one. A following batch keeps this
age, allowing a final relative step back to the first cell. -/
#guard receipt [9,0x81,0x30,2,0x31,0x62,1,0,0x5e,0,1,2,0x5d,0,1,0,0xff,
  0xb0,0x40,0xf8,1,1] 13 == some (6,13,[0],[])

/- The callee sees the entire leaf, including the main call and directory.
The implicit queue is available for the result even without declarations. -/
#guard receipt [8,0x30,0xbf,0x0b,0x0f,0x5c,0,0xb0,0x70] 5 ==
  some (3,5,ReleaseWords.word 9,[])

end RegScript.ReleaseCalls
