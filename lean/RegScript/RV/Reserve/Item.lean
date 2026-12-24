import RegScript.RV.Reserve.Span

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem physical_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 61 s =
      .read 8 (a.plus (s 21) (2^64-8)) fun n =>
        let t := put s 19 n
        if s 25 < n then execute a code k 26 t else execute a code k 63 t := by rfl

private theorem program_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 63 s =
      .read 8 (a.plus (s 21) 0) fun ptr =>
        let t := put s 12 ptr
        if ptr = 0 then execute a code k 53 t else execute a code k 65 t := by rfl

private theorem other_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 53 s = execute a code k 54 (put s 11 (a.plus (s 19) 164)) := by rfl

/-- Check every physical length, including those of nonparticipants.
A null span selects the default contribution without setting the flag. -/
theorem drive_item {r s : Registers} {m : RAM} {f p left acc : Nat} {seen : Bool} {item : Item}
    (k : Nat) (layout : Layout r f) (loop : Loop r s f p left acc seen)
    (more : left ≠ 0) (bound : p+16 ≤ 2^64) (record : Record m f p item) :
    Selected r m f p left acc seen k (resolve item) ((execute rv code (k+132) 61 s).drive m) := by
  obtain ⟨physical, program⟩ := item
  have minus : rv.plus (p+8) (2^64-8) = p := by change (_ + _)%2^64 = _; omega
  rw [physical_step rv s (k+130), loop.ptr more, loop.limit, minus, Trace.drive, record.physical]
  let u := put s 19 physical
  have state : Loop r u f p left acc seen := loop.change (by decide)
  dsimp only
  by_cases high : blockLimit < physical
  · rw [if_pos high, show resolve ⟨physical, program⟩ = none by simp [resolve, high]]
    exact .reject (by omega) state.toActive (fun _ _ => rfl)
  rw [if_neg high, program_step rv u (k+128), state.ptr more,
    show rv.plus (p+8) 0 = p+8 from Nat.mod_eq_of_lt (by omega), Trace.drive]
  let q := readLE m 8 (p+8)
  let t := put u 12 q
  have init : Loop r t f p left acc seen := state.change (by decide)
  have fields := record.span
  dsimp only at fields
  cases program with
  | none =>
    rw [if_pos (show q = 0 from fields),
      show resolve ⟨physical, none⟩ = some (.other physical) by simp [resolve, high],
      other_step rv t (k+127),show t 19 = physical from rfl,allowance (Nat.le_of_not_gt high)]
    have restore : Loop r t f p left acc (seen || (Input.other physical).participates) := by
      simpa [Input.participates] using init
    exact .accept (by omega) (restore.change (by decide)) rfl
      (by change 164+physical ≤ blockLimit+164; omega) (fun _ _ => rfl)
  | some pair =>
    obtain ⟨src, wire⟩ := pair
    obtain ⟨nz, fits, _, base, len, data⟩ := fields
    rw [if_neg nz]
    exact drive_span k layout init rfl (Nat.le_of_not_gt high) rfl fits base len data

end RegScript.RVReserve
