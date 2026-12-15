import RegScript.FourHNativeBits

set_option linter.unusedSimpArgs false

/-! The C++ meta-alphabet loop maintains a prefix of initialized array
elements. Its iteration count is bounded by the number of unused slots.
No uninitialized suffix is read by a previous-width token. -/
namespace RegScript.FourHNative
open FourHWire (Code Read Cursor)

private structure Runs where
  previous : Nat
  zeros : Nat
  long : Nat
  shortBase : Nat
  longBase : Nat
  prevBits : Nat
  zeroBits : Nat
  longBits : Nat

private def runs : Runs := ⟨16,17,18,3,11,2,3,7⟩

private def Runs.cpp (r : Runs) :=
  "bool read_code_widths(Bits &bits, const Code &meta, std::array<uint8_t, LITERALS + DISTANCES> &widths) {\n    size_t at = 0;\n    while (at < widths.size())\n        {\n            const unsigned int s = meta.read(bits);\n            if (!bits.valid)\n                return false;\n            if (s < " ++ toString r.previous ++ ") {\n                widths[at++] = uint8_t(s);\n            } else {\n                if (s == " ++ toString r.previous ++ " && !at)\n                    return false;\n                const unsigned int length = (s == " ++ toString r.long ++ " ? " ++ toString r.longBase ++ " : " ++ toString r.shortBase ++ ") + bits.get(s == " ++ toString r.previous ++ " ? " ++ toString r.prevBits ++ " : s == " ++ toString r.zeros ++ " ? " ++ toString r.zeroBits ++ " : " ++ toString r.longBits ++ ");\n                if (length > widths.size() - at || !bits.valid)\n                    return false;\n                const uint8_t width = s == " ++ toString r.previous ++ " ? widths[at - 1] : 0;\n                std::fill_n(widths.begin() + at, length, width);\n                at += length;\n            }\n        }\n    return true;\n}"

/-- Read the supported loop grammar before selecting the parameters used
by its operational semantics. Clang changes outside it fail elaboration. -/
elab "fourHRunLayout!" : term => do
  let source ← cppDeclaration "read_code_widths" (← Lean.getFileName)
  unless source = runs.cpp do throwError "unsupported native 4h width loop"
  return Lean.mkConst ``runs

private def nativeRuns := fourHRunLayout!

private def base (s : Nat) := if s = nativeRuns.long then nativeRuns.longBase else nativeRuns.shortBase

private def extraWidth (s : Nat) :=
  if s = nativeRuns.previous then nativeRuns.prevBits else if s = nativeRuns.zeros then nativeRuns.zeroBits else nativeRuns.longBits

private theorem extraWidth_small (s : Nat) : extraWidth s ≤ 25 := by
  unfold extraWidth
  split <;> first | decide | split <;> decide

private def priorWidth (w : Array Nat) (s : Nat) :=
  if s = nativeRuns.previous then w.back? else some 0

private def nextWidths (read : Read Nat) (w : Array Nat) : Read (Array Nat) := do
  let s ← read
  if s < nativeRuns.previous then return w.push s
  let prior ← liftM (m := Option) (priorWidth w s)
  let n := base s + (← field (extraWidth s))
  guard (¬n > 437-w.size)
  return w ++ Array.replicate n prior

private theorem step_eq (headerCode : Code) (w : Array Nat) (within : w.size ≤ 437) :
    nextWidths (FourHWire.symbol headerCode) w = FourHWire.widthStep headerCode w := by
  have room (n : Nat) : (¬ n > 437-w.size) = (w.size+n ≤ 437) := propext (by omega)
  unfold nextWidths FourHWire.widthStep
  congr 1; funext s
  rw [field_eq (extraWidth_small s)]
  simp only [priorWidth, base, extraWidth, nativeRuns, runs, room]
  by_cases prev : s = 16 <;> simp [prev] <;> rfl

private theorem step_size (read : Read Nat) (w v : Array Nat) (c c' : Cursor) (room : w.size < 437)
    (got : nextWidths read w c = some (v,c')) : w.size < v.size ∧ v.size ≤ 437 ∧
      (∀ x ∈ v, x ∈ w ∨ x ≤ 15) := by
  simp only [nextWidths, bind, StateT.bind, Option.bind_eq_bind] at got
  cases sym : read c with
  | none => simp [sym] at got
  | some sc =>
    obtain ⟨s,c1⟩ := sc
    simp only [sym, Option.bind_some] at got
    by_cases lit : s < nativeRuns.previous
    · simp [lit, pure, StateT.pure] at got
      obtain ⟨rfl,-⟩ := got
      refine ⟨by simp, by simp; omega, ?_⟩
      intro x hx
      rcases Array.mem_push.mp hx with old|rfl
      · exact Or.inl old
      · exact Or.inr (by change _ < 16 at lit; omega)
    · simp only [if_neg lit, StateT.bind, bind, Option.bind_eq_bind] at got
      cases hw : (liftM (m := Option) (priorWidth w s) : Read Nat) c1 with
      | none => simp [hw] at got
      | some wc =>
        obtain ⟨p,c2⟩ := wc
        simp only [hw, Option.bind_some] at got
        cases hb : field (extraWidth s) c2 with
        | none => simp [hb] at got
        | some ec =>
          obtain ⟨e,c3⟩ := ec
          simp only [hb, Option.bind_some] at got
          by_cases fits : ¬base s+e > 437-w.size
          · simp [guard, fits, pure, StateT.pure] at got
            obtain ⟨rfl,-⟩ := got
            simp only [Array.size_append, Array.size_replicate]
            have pos : 0 < base s := by by_cases h : s = 18 <;> simp [base, nativeRuns, runs, h]
            refine ⟨by omega, by omega, ?_⟩
            intro x hx
            rcases Array.mem_append.mp hx with old|repeated
            · exact Or.inl old
            · have hx := Array.eq_of_mem_replicate repeated
              subst x
              have prior : priorWidth w s = some p := by
                cases raw : priorWidth w s with
                | none => rw [raw] at hw; contradiction
                | some value =>
                  rw [raw] at hw
                  change some (value,c1) = some (p,c2) at hw
                  simp_all
              by_cases prev : s = nativeRuns.previous
              · simp [priorWidth, prev] at prior
                obtain ⟨xs,rfl⟩ := Array.back?_eq_some_iff.mp prior
                simp
              · simp [priorWidth, prev] at prior
                omega
          · simp [guard, fits, failure, Alternative.failure, StateT.failure] at got

def nativeWidths (read : Read Nat) (w : Array Nat) : Read (Array Nat) := fun c =>
  if _atEnd : w.size ≥ 437 then some (w,c) else
    match _step : nextWidths read w c with
    | none => none
    | some (v,c') => nativeWidths read v c'
termination_by 437-w.size
decreasing_by
  have := step_size _ _ _ _ _ (by omega) _step
  omega

theorem widths_eq (headerCode : Code) (w : Array Nat) (fuel : Nat) (c : Cursor)
    (within : w.size ≤ 437) (enough : 437-w.size ≤ fuel) :
    nativeWidths (FourHWire.symbol headerCode) w c = FourHWire.readWidths headerCode fuel w c := by
  induction fuel generalizing w c with
  | zero =>
    have full : w.size = 437 := by omega
    rw [nativeWidths, FourHWire.readWidths]
    simp [full, pure, StateT.pure]
  | succ fuel ih =>
    rw [nativeWidths, FourHWire.readWidths]
    by_cases full : w.size = 437
    · simp [full, pure, StateT.pure]
    · have room : w.size < 437 := by omega
      simp only [dif_neg (show ¬w.size ≥ 437 by omega), if_neg full, bind, StateT.bind,
        Option.bind_eq_bind, ←step_eq headerCode w within]
      cases step : nextWidths (FourHWire.symbol headerCode) w c with
      | none => rfl
      | some vc =>
        obtain ⟨v,c'⟩ := vc
        have bounds := step_size _ _ _ _ _ room step
        exact ih _ _ bounds.2.1 (by omega)

/-- Every completed native width vector has exactly 437 initialized
entries with widths acceptable to the two 15-bit payload tables. -/
theorem width_bounds (read : Read Nat) (w v : Array Nat) (c c' : Cursor)
    (room : w.size ≤ 437) (bounded : ∀ x ∈ w, x ≤ 15)
    (got : nativeWidths read w c = some (v,c')) :
    v.size = 437 ∧ ∀ x ∈ v, x ≤ 15 := by
  rw [nativeWidths] at got
  by_cases full : w.size ≥ 437
  · simp only [dif_pos full, Option.some.injEq, Prod.mk.injEq] at got
    obtain ⟨rfl,rfl⟩ := got
    exact ⟨by omega, bounded⟩
  · simp only [dif_neg full] at got
    split at got
    · contradiction
    · rename_i next c1 step
      have h := step_size _ _ _ _ _ (by omega) step
      apply width_bounds read next v c1 c' h.2.1 _ got
      intro x hx
      exact (h.2.2 x hx).elim (bounded x) id
termination_by 437-w.size
decreasing_by omega

end RegScript.FourHNative
