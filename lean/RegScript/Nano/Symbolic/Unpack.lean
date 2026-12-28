import RegScript.Nano.Symbolic.Signed

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

def canonical (v : Value) (x : BVExpr 64) : Paths (BVExpr 64) := do
  let encoded ← signedWord x
  .split (equal v encoded) (.done x) .reject

theorem canonical_eq (env : BVExpr.Assignment) (v : Value) (x : BVExpr 64) :
    ((canonical v x).eval env).map (value64 env) =
      (do
        guard (readValue env v = VM.CPolicyEncode.encodeBits (value64 env x))
        return value64 env x) := by
  have encoding := signedWord_eq env x
  rw [canonical, Paths.eval_bind]
  cases h : (signedWord x).eval env with
  | none => rw [h] at encoding; contradiction
  | some bs =>
    rw [h, Option.map_some, Option.some.injEq] at encoding
    simp only [← encoding, Option.bind_some, Paths.eval, equal_eq, readValue, guard]
    split <;> rfl

def unpack (format : UInt8) (v : Value) : Paths (BVExpr 64) :=
  match format with
  | 0 => decodeSigned v >>= canonical v
  | 1 | 2 =>
    if v.length ≤ 8 then .done (number (if format = 1 then v.reverse else v)) else .reject
  | _ => .reject

theorem unpack_eq (env : BVExpr.Assignment) (format : UInt8) (v : Value) :
    ((unpack format v).eval env).map (value64 env) =
      ReleaseWords.unpack format (readValue env v) := by
  unfold unpack ReleaseWords.unpack
  split
  · rw [Paths.eval_bind]
    simp only [← decodeSigned_eq, bind, Option.bind_map,
      Option.map_bind, Function.comp_def, canonical_eq]
  · simp only [readValue, List.length_map, guard, ↓reduceIte]
    split
    · simp only [Paths.eval, Option.map_some, number_eq, readValue, List.map_reverse]
      rfl
    · rfl
  · simp only [readValue, List.length_map, guard]
    split
    · simp only [Paths.eval, Option.map_some, number_eq]
      rfl
    · rfl
  · split <;> first | contradiction | rfl

def unpackOp (os : List Nat) (dst : Nat) : Handler :=
  operand os fun v => nextByte fun format =>
    result (unpack format v) fun x =>
      charge (VM.units (max 8 v.length)) (writeWord dst x)

theorem unpackOp_eq {env : BVExpr.Assignment} {ctx : VM.Context} (os : List Nat) (dst : Nat) :
    Correct env ctx (unpackOp os dst)
      (ReleaseWords.boundary (ReleaseMachine.effects os.head?) 0x2d dst) := by
  simp only [unpackOp, ReleaseWords.boundary]
  refine operand_eq os fun v => nextByte_eq fun format => ?_
  refine result_eq _ _ (unpack_eq env format v) fun x => ?_
  rw [show (readValue env v).length = v.length from List.length_map _]
  exact charge_eq _ (writeWord_eq dst x)

end RegScript.NanoBase.Symbolic.Frame
