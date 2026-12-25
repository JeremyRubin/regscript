import ExecPolicyLoad32Code

/-! The stream take writes a descriptor at sp+16 and advances the
  cursor by four. A short witness returns without either store. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc policy take fuel p pos left : Nat} {work : Work} {stream : List UInt8}

abbrev after (v : Registers) (m : RAM) (p pos left : Nat) :=
  Take.after m (v 10+40) (base v+16) p pos 4 left

theorem outside (i : Nat) (localSpan : i < base v+16 ∨ base v+32 ≤ i)
    (cursor : i < v 10+56 ∨ v 10+64 ≤ i) :
    after v m p pos left i = m i :=
  Take.outside _ _ _ _ _ _ _ _ cursor (.inr localSpan)

theorem cursor (size : readLE m 8 (v 10+48) = pos+left) (ok : 4 ≤ left) :
    readLE (after v m p pos left) 8 (v 10+56) = pos+4 := by
  have fits : pos+left < 2^64 := size ▸ read_fits m 8 _
  exact Take.cursor m (v 10+40) (base v+16) p fits ok

private theorem Code.invoke (code : Code (loadLinked text 0) policy take)
    (leaf : Link.Leaf text take rsTakeBytes) (hit : Link.AtPC text domain s fuel (policy+69) w m)
    (active : Active domain v w pc m) (mapped : Mapped domain 360 (v 10))
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 10)
    (pointer : readLE m 8 (v 10+40) = p) (size : readLE m 8 (v 10+48) = pos+left)
    (idx : readLE m 8 (v 10+56) = pos) :
    let a := after v m p pos left
    ∃ u k, Active domain v u pc a ∧ u 10 = (if 4 ≤ left then 1 else 0) ∧
      Link.AtPC text domain s k (policy+74) u a := by
  have image := leaf.toImage
  have next := hit.then_tail image (by decide) (code.setup rv w)
  have call := next.then_tail image (by decide) (Replay.direct_call code.call _)
  let t := put (args rv w) 1 (address (policy+74))
  have frame : Frame domain v t pc m := by
    unfold t args
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have live : Active domain v t pc m :=
    ⟨frame, active.machine, active.dest, active.kind, active.reader⟩
  have := active.stack.top
  have rd : t 10 = v 10+40 := by
    change rv.plus (w 8) 40 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (by omega)
  have out : t 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have fits : pos+left < 2^64 := size ▸ read_fits m 8 _
  obtain ⟨_, steps, ready, ram⟩ := call
  obtain ⟨u, saved, ok, cpu, more, result⟩ := verifier_take (r := t) (pc := policy+74)
    leaf ready ram rfl (by omega) (by omega) fits (by omega)
    (fun i lo hi => mapped i (by omega) (by omega)) (data := p)
    (by rw [rd]; exact pointer) (by rw [rd]; exact size) (by rw [rd]; exact idx)
  rw [rd, out, show t 11 = 4 from rfl] at result
  exact ⟨u, fuel+3+2+18, live.keep saved (fun i lo hi => outside i (by omega) (by omega)),
    ok, cpu, steps.append more, result⟩

theorem Code.checked (code : Code (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (policy+69) w m)
    (active : Active domain v w pc m) (mapped : Mapped domain 360 (v 10))
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 10)
    (pointer : readLE m 8 (v 10+40) = p) (size : readLE m 8 (v 10+48) = pos+left)
    (idx : readLE m 8 (v 10+56) = pos) :
    if left < 4 then Answer text domain s v pc m false
    else
      let a := after v m p pos left
      ∃ u k, Active domain v u pc a ∧ Link.AtPC text domain s k (policy+75) u a := by
  obtain ⟨u, _, live, status, back⟩ :=
    code.invoke leaf hit active mapped room above pointer size idx
  have test := code.status u
  split
  · rename_i short
    rw [if_neg (by omega)] at status
    rw [if_pos status] at test
    have failed := live.toFrame.answer (ok := false) layout leaf.toImage
      (back.then_tail leaf.toImage (by decide) test) status
    rwa [after, Take.after, if_neg (by omega)] at failed
  rename_i enough
  rw [if_pos (by omega)] at status
  rw [if_neg (by omega)] at test
  exact ⟨u, _, live, back.then_tail leaf.toImage (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
