import RegScript.Header

/-! The five RV64 stages share a failure exit. A successful load consumes
one byte even when the following check rejects a zero or oversized digit. -/
namespace RegScript.RVUleb
open RestrictedC
open Compute (Byte)

/-- The final stage uses the whole byte after the width check. -/
def optimized (wire : List Byte) : Nat × Option Nat :=
  match wire with
  | [] => (0, none)
  | a :: xs =>
    let v := a.val &&& 127
    if a.val < 128 then (1, some v) else
    match xs with
    | [] => (1, none)
    | b :: xs =>
      let v := v ||| ((b.val &&& 127) <<< 7)
      if b.val < 128 then (2, if b.val = 0 then none else some v) else
      match xs with
      | [] => (2, none)
      | c :: xs =>
        let v := v ||| ((c.val &&& 127) <<< 14)
        if c.val < 128 then (3, if c.val = 0 then none else some v) else
        match xs with
        | [] => (3, none)
        | d :: xs =>
          let v := v ||| ((d.val &&& 127) <<< 21)
          if d.val < 128 then (4, if d.val = 0 then none else some v) else
          match xs with
          | [] => (4, none)
          | e :: _ =>
            if e.val > 15 then (5, none) else
            (5, if e.val = 0 then none else some (v ||| (e.val <<< 28)))

/-- The cursor advances up to and including the first terminal digit,
stopping sooner if input or the five-byte allowance runs out. -/
private def consumed (wire : List Byte) :=
  min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1))

private theorem step (fuel shift acc : Nat) (b : Byte) (rest : List Byte) :
    uleb32.loop (fuel+1) shift acc (b :: rest) =
      if shift = 28 ∧ b.val > 15 then none else
      let v := acc ||| ((b.val &&& 127) <<< shift)
      if b.val < 128 then
        if shift ≠ 0 ∧ b.val = 0 then none else some (v, rest)
      else uleb32.loop fuel (shift+7) v rest := by
  rw [ReaderProgram.loop]
  simp only [uleb32, Body.eval, Test.eval, Scalar.eval, Bool.and_eq_true]
  simp [Comparison.test]

private theorem empty (fuel shift acc : Nat) :
    uleb32.loop fuel shift acc [] = none := by
  cases fuel <;> rfl

attribute [local simp] optimized consumed step empty List.takeWhile in
private theorem behavior (wire : List Byte) :
    (optimized wire).1 = consumed wire ∧
    (optimized wire).2.map (fun n => (n, wire.drop (optimized wire).1)) =
      Header.nativeU32 wire := by
  change _ ∧ _ = uleb32.loop 5 0 0 wire
  rcases wire with _ | ⟨a, xs⟩
  · exact ⟨rfl, rfl⟩
  by_cases first : a.val < 128
  · simp [*]
  rcases xs with _ | ⟨b, xs⟩
  · simp [*]
  by_cases second : b.val < 128
  · simp [*]
    split <;> rfl
  rcases xs with _ | ⟨c, xs⟩
  · simp [*]
  by_cases third : c.val < 128
  · simp [*]
    split <;> rfl
  rcases xs with _ | ⟨d, xs⟩
  · simp [*]
  by_cases fourth : d.val < 128
  · simp [*]
    split <;> rfl
  rcases xs with _ | ⟨e, xs⟩
  · simp [*]
  simp [*]
  split
  · simp
  · have small : e.val < 128 := by omega
    have mask : e.val &&& 127 = e.val := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) small
    simp [small, mask]
    split <;> rfl

theorem optimized_eq (wire : List Byte) :
    (optimized wire).2.map (fun n => (n, wire.drop (optimized wire).1)) =
      Header.nativeU32 wire :=
  (behavior wire).2

theorem wire_eq (wire : List Byte) :
    (optimized wire).2.map (fun n => (n, wire.drop (optimized wire).1)) =
      Header.readU32 wire :=
  (optimized_eq wire).trans (Header.read_u32_eq wire)

theorem consumed_eq (wire : List Byte) :
    (optimized wire).1 =
      min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length + 1)) :=
  (behavior wire).1

theorem consumed_le (wire : List Byte) :
    (optimized wire).1 ≤ 5 ∧ (optimized wire).1 ≤ wire.length := by
  rw [consumed_eq]
  omega

theorem result_lt {wire : List Byte} {n : Nat} (ok : (optimized wire).2 = some n) :
    n < 2^32 := by
  have h := wire_eq wire
  rw [ok, Option.map_some, Header.readU32] at h
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp h.symm).2

end RegScript.RVUleb
