import WalkExecRepeatEnter

/-! Identify both parts of a REPEAT range in the active program.
  The saved position skips the whole body, even in a nested slice. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site pc addr start owner count reader : Nat}
  {program bs : List UInt8} {work : Work} {calls : UInt32}
  {cur : Suspended} {fs : List Suspended} {live : RoutineDepth.Frames}
  {x : Prefix} {n len : Nat} {ord : UInt8}
open Native.Execute
variable {frames : List Saved} {ids : List Nat} {f : Suspended}
variable {l : Site}

def Suspended.repeatTail (cur : Suspended) (x : Prefix) :=
  {cur with pos := x.stop cur.len}

theorem DriverState.repeatSlices
    (state : DriverState domain v m (caller 11) program count cur fs)
    (head : cur.rest program = 0x50::bs) (parsed : readLoop bs = some x) :
    (cur.repeatBody x).rest program = x.rest.take x.width.toNat ∧
    (cur.repeatTail x).rest program = x.rest.drop x.width.toNat ∧
    (cur.repeatTail x).valid program := by
  obtain ⟨rfl, width⟩ := readLoop.some parsed
  have len := state.unread
  rw [head, List.length_cons, List.length_cons, List.length_cons] at len
  have suffix := Suspended.rest_after (Suspended.rest_after (Suspended.rest_after head))
  have pos : (((cur.afterId program).afterId program).afterId program).pos =
      cur.len-x.rest.length := by
    have step {f : Suspended} {b : UInt8} {tail : List UInt8}
        (h : f.rest program = b::tail) : (f.afterId program).pos = f.pos+1 := by
      simp [Suspended.afterId, h]
    rw [step (Suspended.rest_after (Suspended.rest_after head)),
      step (Suspended.rest_after head), step head]
    omega
  change (((program.drop cur.first).drop (0+(((cur.afterId program).afterId program).afterId
    program).pos)).take (cur.len-(((cur.afterId program).afterId program).afterId
    program).pos)) = x.rest at suffix
  rw [pos, Nat.zero_add] at suffix
  have bound : x.stop cur.len ≤ cur.len := by unfold Prefix.stop; omega
  refine ⟨?_, ?_, bound, state.bounds.2⟩
  · conv => rhs; rw [← suffix, List.take_take, Nat.min_eq_left (by omega)]
    change ((program.drop cur.first).drop (0+(cur.len-x.rest.length))).take
      (x.stop cur.len-(cur.len-x.rest.length)) = _
    rw [Nat.zero_add, Prefix.stop, Nat.add_sub_cancel_left]
  conv => rhs; rw [← suffix, List.drop_take, List.drop_drop]
  change ((program.drop cur.first).drop (0+x.stop cur.len)).take (cur.len-x.stop cur.len) = _
  rw [Nat.zero_add, Prefix.stop, Nat.sub_add_eq]

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
