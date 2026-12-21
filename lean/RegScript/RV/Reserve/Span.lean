import RegScript.RV.Reserve.Select

namespace RegScript.RVReserve
open RV64 Compute

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Outside (f : Nat) (m after : RAM) : Prop :=
  ∀ p, p < f ∨ f+128 ≤ p → after p = m p

theorem Scratch.outside {f : Nat} {m after : RAM} (sc : Scratch f m after) :
    Outside f m after := fun p h => sc p (by omega)

theorem Outside.read {f addr n : Nat} {m after : RAM} (same : Outside f m after)
    (sep : Apart f addr n) : readLE after n addr = readLE m n addr :=
  read_same _ _ fun p _ _ => same p (by unfold Apart at sep; omega)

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
    execute a code (k+2) 47 s =
      .read 8 (a.plus (s 15) 0) fun src =>
        let t := put s 11 src
        if src = 0 then execute a code k 101 t else execute a code k 49 t := by rfl

private theorem len_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 49 s =
      .read 8 (a.plus (s 15) 8) fun len =>
        let t := put s 14 len
        if s 19 < len then execute a code k 101 t else execute a code k 51 t := by rfl

private theorem expansion_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 51 s =
      let cap := a.left (s 22) 4
      let t := put s 15 cap
      if cap < s 14 then execute a code k 101 t else execute a code k 53 t := by rfl

theorem drive_span {r s : Registers} {m after : RAM} {f p left acc physical q src : Nat}
    {wire : List Byte} {seen : Bool} (k : Nat)
    (layout : Layout r f) (loop : Loop r s f p left acc seen) (count : left < 2^64)
    (scratch : Scratch f m after) (size : s 22 = physical) (limit : physical ≤ blockLimit)
    (ptr : s 15 = q) (fits : q+16 ≤ 2^64)
    (base : readLE after 8 q = src) (len : readLE after 8 (q+8) = wire.length)
    (data : src ≠ 0 → Backed after f src wire) :
    Selected r m f p left acc seen k (resolve ⟨physical, some (src, wire)⟩)
      ((execute rv code (k+106) 47 s).drive after) := by
  rw [ptr_step rv s (k+104), ptr, show rv.plus q 0 = q from Nat.mod_eq_of_lt (by omega),
    Trace.drive, base]
  simp only [resolve, Nat.not_lt.mpr limit, if_false]
  let u := put s 11 src
  have state : Loop r u f p left acc seen := loop.change (by decide)
  by_cases null : src = 0
  · rw [if_pos null, if_pos (.inl null)]
    exact .reject (by omega) state.toActive scratch
  rw [if_neg null, len_step rv u (k+102), state.limit,
    show u 15 = q from ptr, show rv.plus q 8 = q+8 from Nat.mod_eq_of_lt (by omega),
    Trace.drive, len]
  dsimp only
  have active : Active r (put u 14 wire.length) f := state.toActive.change (by unfold fixed; omega)
  by_cases large : blockLimit < wire.length
  · rw [if_pos large, if_pos (.inr (.inl large))]
    exact .reject (by omega) active scratch
  have cap : rv.left physical 4 = 16*physical := by
    change slli physical 4 = _
    rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by unfold blockLimit at limit; omega)]
    exact Nat.mul_comm _ _
  rw [if_neg large, expansion_step rv _ (k+100),
    show put u 14 wire.length 22 = physical from size, cap,
    show put u 14 wire.length 14 = wire.length from rfl]
  dsimp only
  by_cases expanded : 16*physical < wire.length
  · rw [if_pos expanded, if_pos (.inr (.inr expanded))]
    exact .reject (by omega) (active.change (by unfold fixed; omega)) scratch
  rw [if_neg expanded, if_neg (by omega : ¬(src = 0 ∨ blockLimit < wire.length ∨ 16*physical < wire.length))]
  have swap : put (put u 14 wire.length) 15 (16*physical) = put (put u 15 (16*physical)) 14 wire.length := by
    funext i
    by_cases eq : i = 14
    · subst i; rfl
    simp [put, eq]
  rw [swap]
  have safe : src < 2^64 := base ▸ read_fits after 8 q
  exact drive_program k layout (state.change (by decide)) count scratch size limit safe rfl
    (Nat.le_of_not_gt large) (data null)

end RegScript.RVReserve
