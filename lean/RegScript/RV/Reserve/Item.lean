import RegScript.RV.Reserve.Span

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private theorem physical_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 41 s =
      .read 8 (a.plus (s 9) (2^64-8)) fun n =>
        let t := put s 22 n
        if s 19 < n then execute a code k 101 t else execute a code k 43 t := by rfl

private theorem program_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+4) 43 s =
      .read 8 (a.plus (s 9) 0) fun ptr =>
      let defaultValue := a.plus 0 (2^64-1)
      let t := put (put s 15 ptr) 11 defaultValue
      .write 4 (a.plus (s 2) 32) (a.low defaultValue)
        (if ptr = 0 then execute a code k 86 t else execute a code k 47 t) := by rfl

/-- Check every physical length, including those of nonparticipants.
A null span selects the default contribution without setting the flag. -/
theorem drive_item {r s : Registers} {m : RAM} {f p left acc : Nat} {seen : Bool} {item : Item}
    (k : Nat) (layout : Layout r f) (loop : Loop r s f p left acc seen)
    (more : left ≠ 0) (count : left < 2^64) (bound : p+16 ≤ 2^64)
    (apart : Apart f p 16) (record : Record m f p item) :
    Selected r m f p left acc seen k (resolve item) ((execute rv code (k+112) 41 s).drive m) := by
  obtain ⟨physical, program⟩ := item
  have minus : rv.plus (p+8) (2^64-8) = p := by change (_ + _)%2^64 = _; omega
  rw [physical_step rv s (k+110), loop.ptr more, loop.limit, minus, Trace.drive, record.physical]
  let u := put s 22 physical
  have state : Loop r u f p left acc seen := loop.change (by decide)
  dsimp only
  by_cases high : blockLimit < physical
  · rw [if_pos high, show resolve ⟨physical, program⟩ = none by simp [resolve, high]]
    exact .reject (by omega) state.toActive (fun _ _ => rfl)
  have room := layout.room
  rw [if_neg high, program_step rv u (k+106), state.ptr more, state.sp,
    show rv.plus (p+8) 0 = p+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus f 32 = f+32 from Nat.mod_eq_of_lt (by omega), Trace.drive]
  dsimp only
  rw [Trace.drive]
  let q := readLE m 8 (p+8)
  let t := put (put u 15 q) 11 (rv.plus 0 (2^64-1))
  let after := storeLE m 4 (f+32) (rv.low (rv.plus 0 (2^64-1)))
  have scratch : Scratch f m after := fun _ _ => store_outside _ _ _ _ _ (by omega)
  have init : Loop r t f p left acc seen := (state.change (by decide)).change (by decide)
  have fields := (record.transfer apart scratch.outside).span
  dsimp only at fields
  rw [scratch.outside.read (show Apart f (p+8) 8 by unfold Apart at *; omega)] at fields
  cases program with
  | none =>
    rw [if_pos (show q = 0 from fields),
      show resolve ⟨physical, none⟩ = some (.other physical) by simp [resolve, high]]
    have restore : Loop r t f p left acc (seen || (Input.other physical).participates) := by
      simpa [Input.participates] using init
    exact Selected.weaken (by omega : k ≤ k+103) (drive_select (v := none) (k+103)
      restore scratch rfl (Nat.le_of_not_gt high) rfl (by simp) rfl)
  | some pair =>
    obtain ⟨src, wire⟩ := pair
    obtain ⟨nz, fits, _, base, len, data⟩ := fields
    rw [if_neg nz]
    exact drive_span k layout init count scratch rfl (Nat.le_of_not_gt high) rfl fits base len data

end RegScript.RVReserve
