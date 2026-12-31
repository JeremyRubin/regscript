import WalkExecAllShaReady
import WalkExecAllShaSegments

/-! Prove the byte total by following the linked length loop once per expanded descriptor. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {s : Cpu} {t u : Registers}
  {m : RAM} {fuel ext pc : Nat}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {xs : Bytes} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {ptr : Nat}
variable {parts : List Bytes}

theorem descriptorLength {p : Nat}
    (table : SegmentOp.Descriptors e.domain m p parts (SegmentValid e)) :
    parts.flatten.length ≤ 520 * parts.length := by
  induction parts generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_, _, _, _, bound, _⟩ := table 0 x rfl
    have := ih table.tail
    rw [List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem lengthLoop {p acc : Nat} {x : Bytes}
    (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (image : Link.Image e.text)
    (hit : Link.AtPC e.text e.domain s fuel (ext+256) u m)
    (stack : ExtensionOp.Stack e.domain t pc)
    (desc : SegmentOp.Descriptors e.domain m p (x::parts) (SegmentValid e))
    (lo : ExtensionOp.base t ≤ p) (hi : p+16*(parts.length+1) ≤ ExtensionOp.base t+1216)
    (size : acc+x.length+parts.flatten.length < 2^64)
    (src : u 12 = p+8) (stop : u 13 = p+8+16*(parts.length+1)) (sum : u 10 = acc) :
    ∃ v n, Preserved u v ∧ v 11 = u 11 ∧ v 10 = acc+x.length+parts.flatten.length ∧
      Link.AtPC e.text e.domain s n (ext+260) v m := by
  induction parts generalizing p acc x fuel u
  all_goals
    obtain ⟨addr, address, len, borrow, width, valid⟩ := desc 0 x rfl
    change readLE m 8 (p+8) = x.length at len
    have top := stack.top
    have fits := stack.fits 2
    let v := nextLengthRegs rv u x.length
    have kept : Preserved u v :=
      ((Preserved.put_reg u 14 _ rfl).trans (.put_reg _ 12 _ rfl)).trans (.put_reg _ 10 _ rfl)
    have ptr : rv.plus (u 12) 16 = p+16+8 := by
      rw [src]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have amount : v 10 = acc+x.length := by
      change rv.plus x.length (u 10) = _
      rw [sum]; exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have step : Link.AtPC e.text e.domain s (fuel+4)
        (if p+16+8 ≠ u 13 then ext+256 else ext+260) v m := by
      apply hit.then_segment image (by decide)
      rw [code.nextLength, show rv.plus (u 12) 0 = p+8 from
        (Nat.mod_eq_of_lt (by omega)).trans (by omega)]
      refine Link.Reaches.load (fun i l r => stack.mapped i (by omega) (by omega)) len ?_
      dsimp only
      rw [ptr]
      split <;> exact Link.Reaches.tail _ _ _ _
    simp only [List.length_nil, List.length_cons] at stop hi
  case nil =>
    rw [if_neg (by omega)] at step
    exact ⟨v, _, kept, rfl, by simpa using amount, step⟩
  case cons y ys ih =>
    rw [if_pos (by omega)] at step
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at size ⊢
    obtain ⟨r, _, hold, same, total, endLoop⟩ := ih step desc.tail (by omega) (by omega)
      size ptr (show v 13 = _ from stop.trans (by omega)) amount
    exact ⟨r, _, kept.trans hold, same, total, endLoop⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
