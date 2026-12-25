import ExecPolicyScriptDecodeCode

/-! Failure leaves the output alone. Success stores the signed word
  and returns one, even when the input encodes negative zero. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (m : RAM)
    (pc dst : Nat) (out : Option UInt64) :=
  ∃ n t a, Preserved v t ∧ (∀ i, i < dst ∨ dst+8 ≤ i → a i = m i) ∧
    Link.AtPC text domain s n pc t a ∧
    match out with
    | none => t 10 = 0
    | some x => t 10 = 1 ∧ readLE a 8 dst = x.toNat

structure Caller (v : Registers) (pc : Nat) : Prop where
  link : v 1 = address pc
  room : address pc < 2^64

theorem Caller.back (caller : Caller v pc) (kept : Preserved v w) :
    jalrTarget (w 1) 0 = address pc := by
  rw [kept 1 rfl, caller.link, target_aligned caller.room (by unfold address origin; omega)]

theorem reject.run (jump : reject (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m)
    (caller : Caller v pc) (kept : Preserved v w) :
    Result text domain s v m pc dst none := by
  have step := jump rv w
  rw [caller.back kept, dispatch_zero] at step
  exact ⟨_, _, _, kept.trans (.put_reg _ _ _ rfl), fun _ _ => rfl,
    hit.then_tail image (by decide) step, rfl⟩

variable (code : Code (loadLinked text 0) site) (image : Link.Image text)
include code image

theorem Code.retire (hit : Link.AtPC text domain s fuel (site+50) w m)
    (caller : Caller v pc) (kept : Preserved v w) :
    Link.AtPC text domain s (fuel+1) pc w m := by
  have step := code.ret w
  rw [caller.back kept, dispatch_zero] at step
  exact hit.then_tail image (by decide) step

theorem Code.fail (hit : Link.AtPC text domain s fuel (site+50) w m)
    (caller : Caller v pc) (kept : Preserved v w) (zero : w 10 = 0) :
    Result text domain s v m pc dst none :=
  ⟨_, _, _, kept, fun _ _ => rfl, code.retire image hit caller kept, zero⟩

theorem Code.done (hit : Link.AtPC text domain s fuel (site+48) w m)
    (caller : Caller v pc) (kept : Preserved v w)
    (ptr : w 12 = dst) (room : dst+8 < 2^64) (value : w 13 = x.toNat) :
    Result text domain s v m pc dst (some x) := by
  have next : Link.AtPC text domain s (fuel+2) (site+50) (put w 10 1)
      (storeLE m 8 dst x.toNat) := by
    apply hit.then_segment image (by decide)
    rw [code.store, ptr, value, show rv.plus dst 0 = dst from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have regs := kept.trans (.put_reg w 10 1 rfl)
  exact ⟨_, _, _, regs, fun i out => store_outside _ _ _ _ _ out,
    code.retire image next caller regs, rfl, read_store _ _ _ _ x.toNat_lt⟩

theorem Code.applySign (hit : Link.AtPC text domain s fuel (site+46) w m)
    (caller : Caller v pc) (kept : Preserved v w)
    (ptr : w 12 = dst) (room : dst+8 < 2^64)
    (value : w 13 = x.toNat) (sign : w 14 = neg.toNat) :
    Result text domain s v m pc dst (some (finishWord neg x)) := by
  have branch := code.negative w
  cases neg
  · rw [if_pos (show w 14 = 0 from sign)] at branch
    exact code.done image (hit.then_tail image (by decide) branch) caller kept ptr room value
  rw [if_neg (by rw [sign]; decide)] at branch
  have next := (hit.then_tail image (by decide) branch).then_tail image (by decide)
    (code.negate rv w)
  refine code.done image next caller (kept.trans (.put_reg _ _ _ rfl)) ptr room ?_
  change rv.minus 0 (w 13) = (0-x).toNat
  rw [value, UInt64.toNat_sub]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
