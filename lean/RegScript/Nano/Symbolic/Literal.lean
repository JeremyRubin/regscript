import RegScript.Nano.Symbolic.Truth

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def compact (k : UInt64 → Handler) : Handler := fun args s =>
  match VM.readCompact args with
  | none => .reject
  | some (n, rest) => k n.toUInt64 rest s

theorem compact_eq {k : UInt64 → Handler} {g : UInt64 → ReleaseMachine.Op Unit}
    (step : ∀ n, Correct env ctx (k n) (g n)) :
    Correct env ctx (compact k) (ReleaseMachine.compactCode >>= g) := by
  intro args s t h
  simp only [compact, ReleaseMachine.compactCode, StateT.run, bind, StateT.bind]
  cases VM.readCompact args with
  | none => exact .none
  | some p => exact step _ p.2 s t h

def inlineBytes (dst : Nat) : Handler :=
  compact fun n => ensure (n.toNat ≤ 520) <|
    charge (VM.units n.toNat) (span n.toNat (writeBytes dst))

theorem inlineBytes_eq (dst : Nat) :
    Correct env ctx (inlineBytes dst) (do
      let n := (← ReleaseMachine.compactCode).toNat
      guard (n ≤ 520)
      ReleaseMachine.debit (VM.units n)
      ReleaseMachine.write dst (← ReleaseMachine.takeCode n)) := by
  unfold inlineBytes
  exact compact_eq fun _ => ensure_eq _ fun _ => charge_eq _ (span_eq _ (writeBytes_eq dst))

def moveValue (os : List Nat) (dst : Nat) : Handler :=
  operand os fun v => charge (VM.units v.length) (lastStep (write dst v))

theorem moveValue_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (moveValue os dst) (do
      let a ← ReleaseWords.operand (ReleaseMachine.effects os.head?)
      ReleaseMachine.debit (VM.units a.length)
      ReleaseMachine.write dst a) := by
  unfold moveValue
  refine operand_eq os fun v => ?_
  rw [show (readValue env v).length = v.length from List.length_map _]
  exact charge_eq _ (writeLast_eq dst v)

def sizeValue (program : Bytes) (os : List Nat) (dst : Nat) : Handler :=
  nextByte fun sel =>
    if sel = 15 then writeBytes dst (ReleaseWords.word program.length)
    else selected os sel fun v => writeBytes dst (ReleaseWords.word v.length)

theorem sizeValue_eq (program : Bytes) (os : List Nat) (dst : Nat) :
    Correct env ctx (sizeValue program os dst) (do
      let sel ← ReleaseMachine.codeByte
      let n ← if sel = 15 then pure program.length else do
        pure (← ReleaseMachine.source os.head? sel).length
      ReleaseMachine.write dst (ReleaseWords.word n)) := by
  unfold sizeValue
  apply nextByte_eq
  intro sel
  split
  · exact writeBytes_eq _ _
  · refine selected_eq os sel fun v => ?_
    rw [show (readValue env v).length = v.length from List.length_map _]
    exact writeBytes_eq _ _

end RegScript.NanoBase.Symbolic.Frame
