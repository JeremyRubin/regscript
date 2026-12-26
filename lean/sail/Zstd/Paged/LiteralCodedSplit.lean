import RegScript.Zstd.LiteralSource
import Zstd.Paged.LiteralHistory

/-! Splitting a literal request at a page boundary leaves the
    same output and the same queue. A zero-available stream at the
    split is checked for exhaustion before the next stream is used. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


open Zstd.LiteralSource

theorem copy_append (old : ByteArray) (ss : List Segment) (x y : Nat) :
    copy old (x+y) ss = (do
      let (part,rest) ← copy old x ss
      copy part y rest) := by
  induction ss generalizing old x with
  | nil =>
    by_cases zero : x = 0
    · simp [copy,zero]
    simp [copy,zero]
  | cons first tail ih =>
    simp only [copy]
    by_cases small : x < first.available
    · rw [Nat.min_eq_left (by omega : x ≤ first.available),
        show min (x+y) first.available = x+min y (first.available-x) by omega,read_append]
      simp only [bind,Option.bind_assoc]
      cases read first.source old x with
      | none => rfl
      | some pair =>
        obtain ⟨cursor,part⟩ := pair
        simp only [Option.bind_some,if_pos small,pure,copy]
        simp only [show x + min y (first.available-x) < first.available ↔
            min y (first.available-x) < first.available-x by omega,
          show first.available-(x+min y (first.available-x)) =
            first.available-x-min y (first.available-x) by omega,
          show x+y-(x+min y (first.available-x)) = y-min y (first.available-x) by omega]
        rfl
    rw [Nat.min_eq_right (by omega : first.available ≤ x+y),
      Nat.min_eq_right (by omega : first.available ≤ x),
      show x+y-first.available = x-first.available+y by omega]
    simp only [bind,Option.bind_assoc,Nat.lt_irrefl,↓reduceIte]
    simp only [bind] at ih
    simp only [ih]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
