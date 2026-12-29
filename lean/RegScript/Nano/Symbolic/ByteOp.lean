import RegScript.Nano.Symbolic.Read
import RegScript.ReleasePolicy

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage VM.CPolicyBytes

private def padded (f : ByteExpr → ByteExpr → ByteExpr) : Value → Value → Value
  | [], bs => bs.map (f (.const 0))
  | xs, [] => xs.map (f · (.const 0))
  | a::xs, b::ys => f a b :: padded f xs ys

private theorem padded_eq (env : BVExpr.Assignment) (f : ByteExpr → ByteExpr → ByteExpr)
    (g : UInt8 → UInt8 → UInt8) (ok : ∀ a b, byte env (f a b) = g (byte env a) (byte env b))
    (x y : Value) :
    readValue env (padded f x y) = VM.paddedZip g (readValue env x) (readValue env y) := by
  unfold readValue
  induction x generalizing y with
  | nil =>
    simp only [padded, VM.paddedZip, List.map_nil, List.map_map, Function.comp_def, ok]
    rfl
  | cons a xs ih =>
    cases y with
    | nil =>
      simp only [padded, VM.paddedZip, List.map_nil, List.map_cons, List.map_map,
        Function.comp_def, ok]
      rfl
    | cons b ys => simp only [padded, VM.paddedZip, List.map_cons, ok, ih]

def byteOutput (k : Kind) (a b : Value) : Value :=
  match k with
  | .xor => padded (fun x y => .bin x .xor y) a b
  | .and => padded (fun x y => .bin x .and y) a b
  | .or => padded (fun x y => .bin x .or y) a b
  | .invert => a.map (fun x => .bin x .xor (.const 255))
  | .reverse => a.reverse

theorem byteOutput_eq (env : BVExpr.Assignment) (k : Kind) (a b : Value) :
    readValue env (byteOutput k a b) = k.output (readValue env a) (readValue env b) := by
  cases k with
  | xor | and | or =>
    simp only [byteOutput, Kind.output]
    exact padded_eq env _ _ (fun _ _ => rfl) a b
  | invert =>
    simp only [readValue, byteOutput, Kind.output, List.map_map]
    rfl
  | reverse => exact List.map_reverse ..

def byteOp (os : List Nat) (dst : Nat) (k : Kind) : Handler :=
  operand os fun a =>
    if k.binary then
      operand os fun b => charge (VM.units (a.length+b.length))
        (lastStep (write dst (byteOutput k a b)))
    else charge (VM.units a.length) (lastStep (write dst (byteOutput k a [])))

theorem byteOp_eq (env : BVExpr.Assignment) (ctx : VM.Context)
    (os : List Nat) (dst : Nat) (k : Kind) :
    Correct env ctx (byteOp os dst k) (ReleaseMachine.bytesOp false os dst k) := by
  simp only [byteOp, ReleaseMachine.bytesOp, ReleaseMachine.input,
    CSource.ReleaseEffects.operand_eq, CSource.ReleaseEffects.choose_eq, Bool.false_eq_true,
    ↓reduceIte]
  refine operand_eq os fun a => ?_
  have len (v : Value) : (readValue env v).length = v.length := List.length_map _
  split
  · refine operand_eq os fun b => ?_
    rw [len, len, ← byteOutput_eq]
    exact charge_eq _ (writeLast_eq _ _)
  · rw [len, show ([] : Bytes) = readValue env [] from rfl, ← byteOutput_eq]
    exact charge_eq _ (writeLast_eq _ _)

theorem byteArm_eq (env : BVExpr.Assignment) (host : ReleaseMachine.Host)
    (os : List Nat) (dst : Nat) (k : Kind) :
    Correct env host.context (byteOp os dst k)
      (ReleaseMachine.runArm false host os k.code dst .byteop) := by
  cases k <;> exact byteOp_eq env host.context os dst _

end RegScript.NanoBase.Symbolic.Frame
