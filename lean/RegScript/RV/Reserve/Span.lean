import RegScript.RV.Reserve.Select

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem Backed.transfer {f src : Nat} {m after : RAM} {wire : List Byte}
    (data : Backed m f src wire) (same : Outside f m after) : Backed after f src wire := by
  refine ⟨data.endPtr, data.away, ?_⟩
  intro i b h
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  have := data.away
  exact (same.read (by unfold Apart; omega)).trans (data.bytes i b h)

theorem Record.transfer {f p : Nat} {m after : RAM} {item : Item}
    (rec : Record m f p item) (apart : Apart f p 16) (same : Outside f m after) :
    Record after f p item := by
  unfold Apart at apart
  refine ⟨(same.read (by unfold Apart; omega)).trans rec.physical, ?_⟩
  have span := rec.span
  dsimp only at span ⊢
  rw [same.read (show Apart f (p+8) 8 by unfold Apart; omega)]
  cases h : item.program <;> rw [h] at span
  case none => exact span
  case some pair =>
    obtain ⟨src, wire⟩ := pair
    obtain ⟨nz, fits, sep, base, len, data⟩ := span
    unfold Apart at sep
    exact ⟨nz, fits, sep, (same.read (by unfold Apart; omega)).trans base,
      (same.read (by unfold Apart; omega)).trans len, fun ne => (data ne).transfer same⟩

private theorem ptr_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+3) 65 s =
      .read 8 (a.plus (s 12) 0) fun src =>
        let t := put (put s 11 src) 10 (a.plus 0 0)
        if src = 0 then execute a code k 27 t else execute a code k 68 t := by rfl

private theorem len_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 68 s =
      .read 8 (a.plus (s 12) 8) fun len =>
        let t := put s 12 len
        if s 25 < len then execute a code k 27 t else execute a code k 70 t := by rfl

private theorem expansion_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 70 s =
      let cap := a.left (s 19) 4
      let t := put s 13 cap
      if cap < s 12 then execute a code k 27 t else execute a code k 72 t := by rfl

theorem drive_span {r s : Registers} {m : RAM} {f p left acc physical q src : Nat}
    {wire : List Byte} {seen : Bool} (k : Nat)
    (layout : Layout r f) (loop : Loop r s f p left acc seen)
    (size : s 19 = physical) (limit : physical ≤ blockLimit)
    (ptr : s 12 = q) (fits : q+16 ≤ 2^64)
    (base : readLE m 8 q = src) (len : readLE m 8 (q+8) = wire.length)
    (data : src ≠ 0 → Backed m f src wire) :
    Selected r m f p left acc seen k (resolve ⟨physical, some (src, wire)⟩)
      ((execute rv code (k+128) 65 s).drive m) := by
  rw [ptr_step rv s (k+125), ptr, show rv.plus q 0 = q from Nat.mod_eq_of_lt (by omega),
    Trace.drive, base]
  simp only [resolve, Nat.not_lt.mpr limit, if_false]
  let u := put (put s 11 src) 10 (rv.plus 0 0)
  have state : Loop r u f p left acc false :=
    loop.resume (((held (.refl _)).put (.inl rfl)).put (.inl rfl)) rfl
  by_cases null : src = 0
  · rw [if_pos null, if_pos (.inl null)]
    exact .zero (by omega) state.toActive (fun _ _ => rfl) rfl
  rw [if_neg null, len_step rv u (k+123), state.limit,
    show u 12 = q from ptr, show rv.plus q 8 = q+8 from Nat.mod_eq_of_lt (by omega),
    Trace.drive, len]
  have got : Loop r (put u 12 wire.length) f p left acc false := state.change (by decide)
  by_cases large : blockLimit < wire.length
  · rw [if_pos large, if_pos (.inr (.inl large))]
    exact .zero (by omega) got.toActive (fun _ _ => rfl) rfl
  have cap : rv.left physical 4 = 16*physical := by
    change slli physical 4 = _
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by unfold blockLimit at limit; omega)]
    exact Nat.mul_comm _ _
  rw [if_neg large, expansion_step rv _ (k+121),
    show put u 12 wire.length 19 = physical from size, cap,
    show put u 12 wire.length 12 = wire.length from rfl]
  have ready : Loop r (put (put u 12 wire.length) 13 (16*physical)) f p left acc false :=
    got.change (by decide)
  by_cases expanded : 16*physical < wire.length
  · rw [if_pos expanded, if_pos (.inr (.inr expanded))]
    exact .zero (by omega) ready.toActive (fun _ _ => rfl) rfl
  rw [if_neg expanded, if_neg (by omega : ¬(src = 0 ∨ blockLimit < wire.length ∨ 16*physical < wire.length))]
  have safe : src < 2^64 := base ▸ read_fits m 8 q
  exact drive_program k layout ready size limit safe rfl rfl (Nat.le_of_not_gt large) (data null)

end RegScript.RVReserve
