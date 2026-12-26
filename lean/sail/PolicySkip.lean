import PolicyExit

/-! All fixed arities, literal payloads and explicit curve widths
  call rs_take with a null output pointer. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Skip (text : List Nat) (start take : Nat) : Prop extends Exit text start where
  leaf : Link.Leaf text take rsTakeBytes
  one : ∀ op w, runSegment (loadLinked text 0) op 2 (start+14) w =
    .tail (address (start+17)) (put w 11 (op.plus 0 1))
  two : ∀ op w, runSegment (loadLinked text 0) op 1 (start+16) w =
    .tail (address (start+17)) (put w 11 (op.plus 0 2))
  three : ∀ op w, runSegment (loadLinked text 0) op 2 (start+37) w =
    .tail (address (start+17)) (put w 11 (op.plus 0 3))
  reader : ∀ op w, runSegment (loadLinked text 0) op 2 (start+49) w =
    .tail (address (start+17)) (put w 10 (op.plus (w 8) 0))
  null : ∀ op w, runSegment (loadLinked text 0) op 3 (start+17) w =
    runSegment (loadLinked text 0) op 2 (start+18) (put w 12 (op.plus 0 0))
  call : Replay.callTarget (loadLinked text 0) (start+18) = some (address take)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {s0 take k : Nat}

theorem Skip.run (code : Skip text start take)
    (hit : Link.AtPC text domain s fuel (start+17) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (rd : w 10 = v 10) (count : w 11 = k) :
    Done text domain s v pc p len m (Wire.fixed k bs) := by
  have setup := code.null rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail code.image (by decide) setup
  have args := (h.write 12 (rv.plus 0 0) (by decide)).write 1 (address (start+20)) (by decide)
  obtain ⟨t, abi, result⟩ := operand_skip code.leaf call (pc := start+20) rfl rd count rfl
    r.header input
  rw [Wire.CPolicyFrame.fixed_prefix]
  by_cases fits : k ≤ bs.length
  · rw [if_pos fits] at result ⊢
    obtain ⟨one, next, suffix⟩ := result
    exact code.afterTake next ((args.resume abi).advance r) r ⟨one, suffix⟩
  rw [if_neg fits] at result ⊢
  exact code.afterTake result.2 (args.resume abi) r result.1

theorem Skip.payload (code : Skip text start take)
    (hit : Link.AtPC text domain s fuel (start+49) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (count : w 11 = k) :
    Done text domain s v pc p len m (Wire.fixed k bs) :=
  code.run (hit.then_tail code.image (by decide) (code.reader rv w))
    (h.write 10 _ (by decide)) r input (h.arg r) count

theorem Skip.fixed (code : Skip text start take)
    (hit : Link.AtPC text domain s fuel (start+route k) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (rd : w 10 = v 10)
    (zero : route k = 17 → w 11 = 0) (small : k < 4) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed k kind bs) := by
  have skip : Done text domain s v pc p len m (Wire.fixed k bs) := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl
    · exact code.run hit h r input rd (zero rfl)
    · exact code.run (hit.then_tail code.image (by decide) (code.one rv w))
        (h.write 11 _ (by decide)) r input rd rfl
    · exact code.run (hit.then_tail code.image (by decide) (code.two rv w))
        (h.write 11 _ (by decide)) r input rd rfl
    exact code.run (hit.then_tail code.image (by decide) (code.three rv w))
      (h.write 11 _ (by decide)) r input rd rfl
  have out := skip.prefix (pre := [kind])
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
