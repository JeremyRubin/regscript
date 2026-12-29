import RegScript.Nano.Symbolic.Public

namespace RegScript.NanoBase.Symbolic.Frame
open ShaMessage Std.Tactic.BVDecide

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def stream (n : Nat) (k : Value → Handler) : Handler := fun args s =>
  if n ≤ s.stream.length then
    k (s.stream.take n) args {s with stream := s.stream.drop n}
  else .reject

theorem streamSized_eq (n : Nat) {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, v.length = n → Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (stream n k) (ReleaseMachine.takeStream n >>= g) := by
  intro args s t h
  simp only [stream, ReleaseMachine.takeStream, StateT.run, bind, StateT.bind, Wire.span,
    ← h.stream, readValue, List.length_take, List.length_map, show min n s.stream.length = n ↔ n ≤ s.stream.length by omega]
  split
  · simp only [← List.map_take, ← List.map_drop]
    exact step (s.stream.take n) (by rw [List.length_take]; omega) args {s with stream := s.stream.drop n}
      {t with stream := readValue env (s.stream.drop n)} {h with stream := rfl}
  · exact .none

theorem stream_eq (n : Nat) {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (stream n k) (ReleaseMachine.takeStream n >>= g) :=
  streamSized_eq n fun v _ => step v

theorem writeLast_eq (dst : Nat) (v : Value) :
    Correct env ctx (lastStep (write dst v)) (ReleaseMachine.write dst (readValue env v)) :=
  lastStep_eq fun _ _ _ h => write_eq dst v h

def read (dst : Nat) : Handler :=
  nextByte fun width =>
  ensure (width.toNat > 0) <|
  stream width.toNat fun v => lastStep (write dst v)

theorem read_eq (dst : Nat) :
    Correct env ctx (read dst) (do
      let width := (← ReleaseMachine.codeByte).toNat
      guard (width > 0)
      ReleaseMachine.write dst (← ReleaseMachine.takeStream width)) := by
  unfold read
  exact nextByte_eq fun _ => ensure_eq _ fun _ => stream_eq _ fun v => writeLast_eq dst v

end RegScript.NanoBase.Symbolic.Frame
