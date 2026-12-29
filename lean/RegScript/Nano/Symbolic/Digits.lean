import RegScript.Nano.Symbolic.Fields
import RegScript.Nano.Symbolic.Write
import RegScript.ReleaseDigitFields

namespace RegScript.NanoBase.Symbolic.Digits
open ShaMessage Std.Tactic.BVDecide ReleaseDigitFields

def compile (v : Value) (off : Nat) (f : Fields) : Option Value := do
  let w := f.width.toNat
  guard (off + w*f.count ≤ 8*v.length)
  let packed := ByteOutput.pack v.reverse
  return (List.range f.count).map fun i =>
    .extract 0 8 (.extract (8*v.length-(off+i*w+w)) w packed)

def output (v : List UInt8) (off : Nat) (f : Fields) : Option (List UInt8) := do
  let w := f.width.toNat
  guard (1 ≤ w ∧ w ≤ 8 ∧ 1 ≤ f.count ∧ f.count ≤ 64 ∧ off+w*f.count ≤ 8*v.length)
  return (List.range f.count).map fun i =>
    (VM.field (VM.unsigned v) (8*v.length) (off+i*w) w).toUInt8

theorem compile_eq (v : Value) (off : Nat) (hi lo : UInt8) (env : BVExpr.Assignment) :
    (compile v off (decode hi lo)).map (readValue env) =
      output (readValue env v) off (decode hi lo) := by
  obtain ⟨_, cn, cx, wn, wx⟩ := bounds hi lo
  simp only [compile, output, readValue, List.length_map, guard, cn, cx, wn, wx, true_and]
  split
  · simp only [pure, bind, Option.bind_some, Option.map_some, readValue, List.map_map]
    apply congrArg some
    apply congrArg (fun g => (List.range (decode hi lo).count).map g)
    funext i
    simp only [Function.comp_apply, ← extract_eq, byte, BVExpr.eval_extract]
    rfl
  · rfl

def execute (os : List Nat) (dst : Nat) (hi lo offset : UInt8) (s : State) : Paths State :=
  let f := decode hi lo
  match (source os f.source s).bind (fun v => compile v offset.toNat f) with
  | none => .reject
  | some out => debit f.count s >>= write dst out

theorem execute_eq {args : List UInt8} (os : List Nat) (dst : Nat) (hi lo offset : UInt8)
    {s : State} {t : ReleaseMachine.State} {ctx : VM.Context} {env : BVExpr.Assignment}
    (h : RepresentsCode env ctx args s t) :
    let f := decode hi lo
    Option.Rel (RepresentsCode env ctx args) ((execute os dst hi lo offset s).eval env)
      ((ReleaseMachine.source os.head? f.source t).bind fun a =>
        (output a.1 offset.toNat f).bind fun out =>
          ((ReleaseMachine.debit f.count a.2).map Prod.snd).bind fun u =>
            (ReleaseMachine.write dst out u).map Prod.snd) := by
  dsimp only [execute]
  rw [source_eq os _ h]
  cases source os (decode hi lo).source s with
  | none => exact .none
  | some v =>
    simp only [Option.map_some, Option.bind_some, ← compile_eq]
    cases compile v offset.toNat (decode hi lo) with
    | none => exact .none
    | some out =>
      simp only [Option.map_some, Option.bind_some]
      exact Paths.bind_rel (debit_eq _ h) (fun _ _ hu => write_eq dst out hu)

end RegScript.NanoBase.Symbolic.Digits
