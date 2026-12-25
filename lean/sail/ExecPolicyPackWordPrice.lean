import ExecPolicyPackWordCode

/-! Encoding a word always costs at least one unit, even for the
  empty encoding of zero. A ninth output byte costs another unit. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

def WordReady (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy : Nat) (m : RAM) (out : Bytes) :=
  ∃ f t z, Active domain v t pc z ∧ t 10 = VM.units (max 8 out.length) ∧ t 13 = out.length ∧
    (∀ i, i < base v+560 ∨ base v+569 ≤ i → z i = m i) ∧
    SourceOp.Borrow domain z (base v+560) out ∧ Link.AtPC text domain s f (policy+1144) t z

theorem WordCode.weigh {z : RAM} (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1135) w z)
    (live : Active domain v w pc z) (size : w 13 = out.length)
    (same : ∀ i, i < base v+560 ∨ base v+569 ≤ i → z i = m i)
    (data : SourceOp.Borrow domain z (base v+560) out) (small : out.length ≤ 9) :
    WordReady text domain s v pc policy m out := by
  have held : Preserved w (wordPrice rv w) := by
    unfold wordPrice
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨_, _, z, live.keep held (fun _ _ _ => rfl), ?_, size, same, data,
    hit.then_tail image (by decide) (code.price rv w)⟩
  change rv.plus (rv.xor (rv.ltU (w 13) 9) 1) 1 = _
  rw [size]
  by_cases low : out.length < 9
  · rw [show rv.ltU out.length 9 = 1 from if_pos low,
      show rv.plus (rv.xor 1 1) 1 = 1 from rfl]
    unfold VM.units
    omega
  rw [show rv.ltU out.length 9 = 0 from if_neg low,
    show rv.plus (rv.xor 0 1) 1 = 2 from rfl]
  unfold VM.units
  omega

theorem WordCode.script (code : WordCode (loadLinked text 0) policy helper)
    (encode : Unpack.Encode text helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1131) w m)
    (active : Active domain v w pc m) (word : w 11 = x.toNat)
    (small : (VM.CPolicyEncode.encodeBits x).length ≤ 9) :
    WordReady text domain s v pc policy m (VM.CPolicyEncode.encodeBits x) := by
  have := active.stack.top
  have := active.stack.fits 2
  have setup := code.args rv w
  rw [active.sp, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)] at setup
  let t := put (put w 10 (base v+560)) 1 (address (policy+1134))
  have live : Active domain v t pc m :=
    ⟨(active.put 10 _ (by decide)).put 1 _ (by decide),
      active.machine, active.dest, active.kind, active.reader⟩
  have start : Link.AtPC text domain s (fuel+1+2) helper t m :=
    (hit.then_tail image (by decide) setup).then_tail image (by decide)
      (Replay.direct_call code.call _)
  obtain ⟨_, u, z, held, same, back, len, data⟩ :=
    encode start (pc := policy+1134) rfl (dst := base v+560) rfl word (by omega)
      (fun i lo hi => active.stack.mapped i (by omega) (by omega))
  have saved := live.keep held (fun i lo _ => same i (by omega))
  have resume := code.resume rv u
  rw [len, show rv.plus (VM.CPolicyEncode.encodeBits x).length 0 =
      (VM.CPolicyEncode.encodeBits x).length from Nat.mod_eq_of_lt (by omega)] at resume
  exact code.weigh image (back.then_tail image (by decide) resume)
    (saved.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)) rfl same data small

theorem WordCode.noBytes (code : WordCode (loadLinked text 0) policy helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+1142) w m)
    (active : Active domain v w pc m) : WordReady text domain s v pc policy m [] := by
  have := active.stack.top
  have := active.stack.fits 2
  have kept : Preserved w (put (put w 13 0) 10 1) :=
    Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)
  exact ⟨_, _, m, active.keep kept (fun _ _ _ => rfl), rfl, rfl, fun _ _ => rfl,
    ⟨by simp; omega, fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi), by simp⟩,
    hit.then_tail image (by decide) (code.zero w)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
