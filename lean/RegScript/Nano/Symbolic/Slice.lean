import RegScript.Nano.Symbolic.Fields
import RegScript.Nano.Symbolic.Write

namespace RegScript.NanoBase.Symbolic.Slice
open ShaMessage Std.Tactic.BVDecide ReleaseSliceFields

/-- The caller decodes the offset and charges the width before reading. -/
def execute (program : List UInt8) (os : List Nat) (dst start : Nat) (f : Fields)
    (s : State) : Paths State :=
  if f.program then
    if start + f.length ≤ program.length then
      write dst (((program.drop start).take f.length).map literal) s
    else .reject
  else
    match (source os f.selector s).bind fun v =>
        sliceOut v f.bytes start f.length f.width.toUInt8.toNat with
    | some out => write dst out s
    | none => .reject

theorem execute_eq {args : List UInt8} (program : List UInt8) (os : List Nat) (dst start : Nat) (f : Fields)
    {s : State} {t : ReleaseMachine.State} {ctx : VM.Context} {env : BVExpr.Assignment}
    (h : RepresentsCode env ctx args s t) :
    Option.Rel (RepresentsCode env ctx args) ((execute program os dst start f s).eval env)
      (if f.program then
        if start + f.length ≤ program.length then
          (ReleaseMachine.write dst ((program.drop start).take f.length) t).map Prod.snd
        else none
      else
        (ReleaseMachine.source os.head? f.selector t).bind fun a =>
          (ReleaseMachine.sliceOut false a.1 f.bytes start f.length f.width.toUInt8.toNat).bind
            fun out => (ReleaseMachine.write dst out a.2).map Prod.snd) := by
  unfold execute
  split
  · split
    · have result := write_eq dst (((program.drop start).take f.length).map literal) h
      rw [literal_eq] at result
      exact result
    · exact .none
  · rw [source_eq os f.selector h]
    cases source os f.selector s with
    | none => exact .none
    | some v =>
      simp only [Option.map_some, Option.bind_some, readValue, ← sliceOut_eq]
      cases sliceOut v f.bytes start f.length f.width.toUInt8.toNat with
      | none => exact .none
      | some out => exact write_eq dst out h

end RegScript.NanoBase.Symbolic.Slice
