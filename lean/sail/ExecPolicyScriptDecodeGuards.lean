import ExecPolicyScriptDecodeStart

/-! The high byte of a nine-byte number may contain only a sign.
  Reject longer magnitudes before the first shift. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

private theorem Code.ninth (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+8) w m)
    (caller : Caller v pc) (room : dst+8 < 2^64) (args : Args v w p (xs.length+1) dst)
    (len : w 13 = xs.length+1) (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (eight : xs.length = 8) :
    Result text domain s v m pc dst (decodeBits (xs ++ [top])) := by
  have fit := span.room
  rw [List.length_append,List.length_singleton] at fit
  have addr : rv.plus (w 10) 8 = p+xs.length := by
    rw [args.ptr,← eight]
    exact Nat.mod_eq_of_lt (by omega)
  let u := put (put w 14 top.toNat) 14 (rv.mask top.toNat 127)
  have next : Link.AtPC text domain s (fuel+3)
      (if top%128 = 0 then site+13 else site+11) u m := by
    apply hit.then_segment image (by decide)
    rw [code.high,addr]
    obtain ⟨mapped,byte⟩ := lastByte span
    refine Link.Reaches.load mapped byte ?_
    change Link.Reaches _ (if rv.mask top.toNat 127 = 0 then .tail (address (site+13)) u
      else .tail (address (site+11)) u) _ _
    rw [(digit.mask top).2.2.1]
    by_cases zero : top%128 = 0
    · rw [zero,UInt8.toNat_zero,if_pos rfl,if_pos rfl]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (show (top%128).toNat ≠ 0 from fun h => zero (UInt8.toNat.inj h)),if_neg zero]
    exact Link.Reaches.tail _ _ _ _
  have kept : Preserved v u :=
    (args.regs.trans (.put_reg _ 14 _ rfl)).trans (.put_reg _ 14 _ rfl)
  by_cases zero : top%128 = 0
  · rw [if_pos zero] at next
    exact code.readSign image next caller room ⟨kept,args.ptr,args.size,args.output⟩
      len span (by omega) (.inr zero)
  rw [if_neg zero] at next
  rw [decode_last xs top (by omega), if_neg (not_or.mpr ⟨by omega,zero⟩)]
  exact code.invalid.run image next caller kept

theorem Code.nonempty (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+6) w m)
    (caller : Caller v pc) (room : dst+8 < 2^64) (args : Args v w p (xs.length+1) dst)
    (len : w 13 = xs.length+1) (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (bound : xs.length ≤ 8) :
    Result text domain s v m pc dst (decodeBits (xs ++ [top])) := by
  let u := put w 14 9
  have step : runSegment (loadLinked text 0) rv 2 (site+6) w =
      if w 13 ≠ 9 then .tail (address (site+13)) u else .tail (address (site+8)) u :=
    code.nine rv w
  have fresh : Args v u p (xs.length+1) dst :=
    ⟨args.regs.trans (.put_reg _ 14 9 rfl),args.ptr,args.size,args.output⟩
  rw [len] at step
  by_cases small : xs.length < 8
  · rw [if_pos (by omega)] at step
    exact code.readSign image (hit.then_tail image (by decide) step) caller room fresh
      len span bound (.inl small)
  rw [if_neg (by omega)] at step
  exact code.ninth image (hit.then_tail image (by decide) step) caller room fresh
    len span (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
