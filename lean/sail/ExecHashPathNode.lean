import ExecHashPathNodeCode

/-! The right shift of the all-ones word enforces an exact packed-width
  bound, including the eight-byte case. Resolve the selector only after
  the address has passed that check. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {m a : RAM} {s : Cpu}
  {pc start fuel source take index width size : Nat} {mode packed sel : UInt8}

theorem PathArgs.keep (args : PathArgs domain v w pc m index width size mode)
    (held : Preserved w t) (same : ∀ i, base v+1240 ≤ i → i < v 2 → a i = m i) :
    PathArgs domain v t pc a index width size mode :=
  ⟨args.toFrame.keep held same, (held 9 rfl).trans args.machine, (held 8 rfl).trans args.dst,
    (held 18 rfl).trans args.len, (held 19 rfl).trans args.idx, (held 22 rfl).trans args.high,
    (held 21 rfl).trans args.flags⟩

theorem PathArgs.put (args : PathArgs domain v w pc m index width size mode)
    (d x : Nat) (ok : volatile d = true ∨ d = 1 ∨ d = 20) :
    PathArgs domain v (RV64.put w d x) pc m index width size mode := by
  refine ⟨args.toFrame.put d x (ok.imp_right (by rintro (rfl|rfl) <;> decide)),
    (if_neg ?_).trans args.machine, (if_neg ?_).trans args.dst, (if_neg ?_).trans args.len,
    (if_neg ?_).trans args.idx, (if_neg ?_).trans args.high, (if_neg ?_).trans args.flags⟩ <;>
    rintro rfl <;> simp [volatile] at ok

private theorem pathMask.value {hi : Nat} (bound : hi ≤ 7) :
    pathMask rv hi + 1 = 256^(1+hi) := by
  have : hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 ∨ hi = 4 ∨ hi = 5 ∨ hi = 6 ∨ hi = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem pathMask.boundWord (packed : UInt8) :
    pathMask rv (rv.right packed.toNat 5) + 1 = 256^(1+packed.toNat/32) := by
  rw [show rv.right packed.toNat 5 = packed.toNat/32 from Nat.shiftRight_eq_div_pow _ _]
  exact pathMask.value (by have := packed.toNat_lt; omega)

private theorem PathNodeCode.check (code : PathNodeCode (loadLinked text 0) start source take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+226) w m)
    (active : Active domain v w pc m) (idx : w 19 = index)
    (field : readLE m 1 (base v+111) = packed.toNat) :
    let t := pathLimit rv w packed.toNat
    Active domain v t pc m ∧ t 19 = index ∧ t 22 = packed.toNat/32 ∧ t 10 = packed.toNat ∧
      Link.AtPC text domain s (fuel+7)
        (if index < 256^(1+packed.toNat/32) then start+233 else start+400) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  refine ⟨?_, idx, Nat.shiftRight_eq_div_pow _ _, rfl, ?_⟩
  · unfold pathLimit
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact active
  apply hit.then_segment image (by decide)
  rw [code.limit, idx, active.sp, show rv.plus (base v) 111 = base v+111 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) field ?_
  have mask : pathLimit rv w packed.toNat 11 + 1 = 256^(1+packed.toNat/32) :=
    pathMask.boundWord packed
  dsimp only
  split <;> rename_i test
  · rw [if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

private theorem PathNodeCode.decode (code : PathNodeCode (loadLinked text 0) start source take)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+233) w m)
    (active : Active domain v w pc m) (idx : w 19 = index)
    (high : w 22 = packed.toNat/32) (field : w 10 = packed.toNat)
    (selector : readLE m 1 (base v+110) = sel.toNat)
    (flags : readLE m 1 (base v+167) = mode.toNat) :
    ∃ t, PathArgs domain v t pc m index (1+packed.toNat/32) (1+packed.toNat%32) mode ∧
      t 11 = sel.toNat ∧ Link.AtPC text domain s (fuel+6)
        (if sel = 0xff then start+360 else start+239) t m := by
  let t := pathDecode rv w sel.toNat mode.toNat
  have := active.stack.top
  have := active.stack.fits 2
  have len : t 18 = 1+packed.toNat%32 := by
    change rv.plus (rv.mask (w 10) 31) 1 = _
    rw [field, show rv.mask packed.toNat 31 = packed.toNat%32 from Nat.and_two_pow_sub_one_eq_mod _ 5]
    simp only [rv, add]
    omega
  have frame : Frame domain v t pc m := by
    unfold t pathDecode
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨t, ⟨frame, active.machine, active.dst, len, idx, high.trans (by omega), rfl⟩, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.select, active.sp, show rv.plus (base v) 110 = base v+110 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 167 = base v+167 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) selector ?_
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) flags ?_
  dsimp only
  simp only [show pathDecode rv w sel.toNat mode.toNat 12 = (0xff : UInt8).toNat from rfl, UInt8.toNat_inj]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PathNodeCode.validate (code : PathNodeCode (loadLinked text 0) start source take)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+226) w m)
    (active : Active domain v w pc m) (idx : w 19 = index)
    (flags : readLE m 1 (base v+167) = mode.toNat)
    (field : readLE m 1 (base v+111) = packed.toNat)
    (selector : readLE m 1 (base v+110) = sel.toNat) :
    if index < 256^(1+packed.toNat/32) then
      ∃ t, PathArgs domain v t pc m index (1+packed.toNat/32) (1+packed.toNat%32) mode ∧
        t 11 = sel.toNat ∧ Link.AtPC text domain s (fuel+7+6)
          (if sel = 0xff then start+360 else start+239) t m
    else PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨frame, same, high, value, next⟩ := code.check image hit active idx field
  split <;> rename_i ok
  · rw [if_pos ok] at next
    exact code.decode image next frame same high value selector flags
  rw [if_neg ok] at next
  exact frame.toFrame.abort layout image next

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
