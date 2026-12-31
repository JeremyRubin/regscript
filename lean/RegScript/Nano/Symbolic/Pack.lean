import RegScript.Nano.Symbolic.Magnitude

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def result (p : Paths α) (k : α → Handler) : Handler :=
  fun args s => p >>= fun a => k a args s

theorem result_eq (p : Paths α) (read : α → β) {v : Option β}
    {k : α → Handler} {g : β → ReleaseMachine.Op Unit}
    (ok : (p.eval env).map read = v)
    (step : ∀ a, Correct env ctx (k a) (g (read a))) :
    Correct env ctx (result p k) (liftM v >>= g) := by
  subst v
  intro args s t h
  rw [result, Paths.eval_bind]
  cases p.eval env with
  | none => exact .none
  | some a => exact step a args s t h

def pack (format : UInt8) (x : BVExpr 64) : Paths Value :=
  match format with
  | 0 => signedWord x
  | 1 => magnitude 8 x []
  | 2 => do return (← magnitude 8 x []).reverse
  | _ => .reject

theorem pack_eq (env : BVExpr.Assignment) (format : UInt8) (x : BVExpr 64) :
    ((pack format x).eval env).map (readValue env) =
      ReleaseWords.pack format (value64 env x) := by
  have mag := magnitude_eq env 8 x [] (value64 env x).toNat_lt
  unfold pack ReleaseWords.pack
  split
  · exact signedWord_eq env x
  · exact mag
  · rw [Paths.eval_bind]
    cases e : (magnitude 8 x []).eval env with
    | none => rw [e] at mag; contradiction
    | some v =>
      simp only [e, Option.map_some, Option.some.injEq, readValue, List.map_nil,
        List.nil_append] at mag
      change some (v.reverse.map (byte env)) = _
      rw [List.map_reverse, mag]; rfl
  · split <;> first | contradiction | rfl

def packOp (os : List Nat) (dst : Nat) : Handler :=
  operand os fun input => nextByte fun format =>
    ensure (input.length = 8) <|
    result (pack format (wordNumber input)) fun out =>
      charge (VM.units (max 8 out.length)) (lastStep (write dst out))

theorem packOp_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (packOp os dst)
      (ReleaseWords.boundary (ReleaseMachine.effects os.head?) 0x2e dst) := by
  simp only [packOp, ReleaseWords.boundary]
  refine operand_eq os fun v => nextByte_eq fun format => ?_
  rw [show (readValue env v).length = v.length from List.length_map _, ← wordNumber_eq]
  refine ensure_eq _ fun _ => result_eq _ _ (pack_eq env format (wordNumber v)) fun out => ?_
  rw [show (readValue env out).length = out.length from List.length_map _]
  exact charge_eq _ (writeLast_eq dst out)

end RegScript.NanoBase.Symbolic.Frame
