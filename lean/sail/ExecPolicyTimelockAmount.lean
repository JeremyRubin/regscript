import ExecPolicyTimelockAmountGuards
import ExecPolicyScriptDecodeStart

/-! Replay the inline timelock decoder for an arbitrary borrowed input.
  Oversized spans are rejected before reading the bytes or the table. -/
namespace RegScript.RV64.SailProof.PolicyOp.Timelock

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open ScriptDecode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {policy pc fuel p table i acc n : Nat} {kind b top : UInt8} {xs : Bytes} {neg : Bool}

variable {work : CSource.Charge.Work} {op : UInt8}

private theorem AmountCode.readHigh (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+116) w m)
    (frame : Frame domain v w pc m) (ptr : w 11 = table) (kindEq : w 18 = kind.toNat)
    (len : w 13 = xs.length+1) (span : Pair.Span domain v m 16 p (xs ++ [top]))
    (bound : xs.length ≤ 4) :
    AmountResult text domain s v pc policy table kind m (PolicyNumber.timelockAmount (xs ++ [top])) := by
  have topPtr := frame.stack.top
  have fits := frame.stack.fits 2
  have room := span.value.room
  rw [List.length_append, List.length_singleton] at room
  let stop := rv.plus p (w 13)
  have atEnd : stop = p+(xs.length+1) := by
    unfold stop
    rw [len]
    exact Nat.mod_eq_of_lt room
  have addr : rv.plus stop (2^64-1) = p+xs.length := by
    rw [atEnd]
    simp only [rv, add]
    omega
  let t := put (put (put (put w 12 p) 14 stop) 10 top.toNat) 15 (rv.mask top.toNat 127)
  have step : Link.AtPC text domain s (fuel+5)
      (if top.toNat%128 = 0 then policy+765 else policy+121) t m := by
    apply hit.then_segment image (by decide)
    rw [code.high, frame.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => frame.stack.mapped k (by omega) (by omega))
      span.pointer ?_
    dsimp only
    rw [show rv.plus (rv.plus p (w 13)) (2^64-1) = _ from addr]
    obtain ⟨mapped, byte⟩ := ScriptDecode.lastByte span.value
    refine Link.Reaches.load mapped byte ?_
    change Link.Reaches _ (if rv.mask top.toNat 127 = 0 then .tail (address (policy+765)) t
      else .tail (address (policy+121)) t) _ _
    rw [(digit.mask top).2.2.1, UInt8.toNat_mod, show (128 : UInt8).toNat = 128 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Frame domain v t pc m := by
    unfold t
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact frame
  by_cases zero : top.toNat%128 = 0
  · rw [if_pos zero] at step
    exact code.zeroDigit (top := top) (p := p) layout image step live ptr kindEq rfl len rfl atEnd span.value bound zero
  rw [if_neg zero] at step
  exact code.nonzeroDigit (top := top) (p := p) layout image step live ptr kindEq rfl len rfl span.value bound zero

private theorem AmountCode.readTable (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+114) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work)
    (span : Pair.Span domain v m 16 p xs)
    (env : readLE m 8 (v 10+8) = table) (kindEq : w 18 = kind.toNat)
    (len : w 13 = xs.length) (bound : xs.length ≤ 5) :
    AmountResult text domain s v pc policy table kind m (PolicyNumber.timelockAmount xs) := by
  let t := put w 11 table
  have step : Link.AtPC text domain s (fuel+2)
      (if xs.length = 0 then policy+677 else policy+116) t m := by
    apply hit.then_segment image (by decide)
    rw [code.table, active.machine, show rv.plus (v 10) 8 = v 10+8 from
      Nat.mod_eq_of_lt (by have := machine.room; omega)]
    refine Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega)) env ?_
    dsimp only
    rw [len]
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Frame domain v t pc m := active.toFrame.put 11 _ (by decide)
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at step
    have next := step.then_tail image (by decide) (code.empty rv t)
    rw [List.length_eq_zero_iff.mp empty]
    exact code.finish (n := 0) (neg := false) layout image next (live.put 12 _ (by decide))
      rfl kindEq rfl (by decide) (len.trans empty)
  rw [if_neg empty] at step
  obtain ⟨ys, top, rfl⟩ := splitLast empty
  rw [List.length_append, List.length_singleton] at bound len
  exact code.readHigh (top := top) (xs := ys) layout image step live rfl kindEq len span (by omega)

theorem AmountCode.run (code : AmountCode (loadLinked text 0) policy)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+111) w m)
    (active : Active domain v w pc m) (machine : VerifyMachine domain v m work)
    (span : Pair.Span domain v m 16 p xs)
    (env : readLE m 8 (v 10+8) = table) (kind : v 12 = op.toNat) :
    match PolicyNumber.timelockAmount xs with
    | none => Answer text domain s v pc m false
    | some amount => ∃ n u, Frame domain v u pc m ∧ u 11 = table ∧ u 12 = amount ∧
        u 18 = op.toNat ∧ Link.AtPC text domain s n (policy+812) u m := by
  change AmountResult text domain s v pc policy table op m (PolicyNumber.timelockAmount xs)
  have topPtr := active.stack.top
  have fits := active.stack.fits 2
  let t := put (put w 13 xs.length) 10 5
  have step : Link.AtPC text domain s (fuel+3)
      (if 5 < xs.length then policy+987 else policy+114) t m := by
    apply hit.then_segment image (by decide)
    rw [code.width, active.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => active.stack.mapped k (by omega) (by omega))
      span.size ?_
    change Link.Reaches _ (if 5 < xs.length then .tail (address (policy+987)) t
      else .tail (address (policy+114)) t) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Active domain v t pc m :=
    ⟨(active.toFrame.put 13 _ (by decide)).put 10 _ (by decide),
      active.machine, active.dest, active.kind, active.reader⟩
  by_cases wide : 5 < xs.length
  · rw [if_pos wide] at step
    have rejected : PolicyNumber.timelockAmount xs = none := by
      simp [PolicyNumber.timelockAmount, guard, Nat.not_le.mpr wide, failure]
    rw [rejected]
    exact live.toFrame.abort layout image step
  rw [if_neg wide] at step
  exact code.readTable layout image step live machine span env (live.kind.trans kind) rfl (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Timelock
