import ExecHashChainRead

/-! A CHAIN seed is either a source span of at most 32 bytes or a
  direct witness draw of exactly the packed state width. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte source take segments p len : Nat} {xs tail : Bytes}
  {seed digit stop packed : UInt8}

theorem ChainReadCode.selectSeed (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+130) w m)
    (live : Active domain v w pc m) (sel : readLE m 1 (base v+88) = seed.toNat)
    (field : readLE m 1 (base v+104) = packed.toNat) (room : v 10+40 < 2^64) :
    if seed = 0xff then
      ∃ n t, Active domain v t pc m ∧ t 1 = address (start+196) ∧
        t 10 = v 10+40 ∧ t 11 = 1 + packed.toNat%32 ∧ t 12 = base v+48 ∧
        Link.AtPC text domain s n take t m
    else
      ∃ n t, Active domain v t pc m ∧ t 1 = address (start+137) ∧
        t 10 = v 10 ∧ t 11 = seed.toNat ∧ t 12 = base v+48 ∧
        Link.AtPC text domain s n source t m := by
  let r := put (put w 11 seed.toNat) 10 255
  have ready : Active domain v r pc m := (live.put _ _ (by decide)).put _ _ (by decide)
  have next : Link.AtPC text domain s (fuel+3)
      (if seed = 0xff then start+189 else start+133) r m := by
    apply hit.then_segment image (by decide)
    rw [code.seed, live.slot 88 (by decide)]
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by have := live.stack.top; omega)
      (by have := live.stack.top; omega)) sel ?_
    change Link.Reaches _ (if seed.toNat = 255 then _ else _) _ _
    have eq : seed.toNat = 255 ↔ seed = 0xff := by
      change seed.toNat = (0xff:UInt8).toNat ↔ _
      exact UInt8.toNat_inj
    simp only [eq]
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i marker
  · rw [if_pos marker] at next
    let u := chainTake rv r packed.toNat
    have setup : Link.AtPC text domain s (fuel+3+5) (start+194) u m := by
      apply next.then_segment image (by decide)
      rw [code.streamSetup, ready.slot 104 (by decide)]
      have := live.stack.top
      exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
        field (Link.Reaches.tail _ _ _ _)
    have call := setup.then_tail image (by decide) (Replay.direct_call code.streamCall _)
    have cursor : rv.plus (r 9) 40 = v 10+40 := by
      rw [ready.machine]
      exact Nat.mod_eq_of_lt room
    have amount : rv.plus (rv.mask packed.toNat 31) 1 = 1 + packed.toNat%32 := by
      have lo : rv.mask packed.toNat 31 = packed.toNat%32 := Nat.and_two_pow_sub_one_eq_mod _ 5
      rw [lo, Nat.add_comm 1]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, _, ?_, rfl, cursor, amount, ready.slot 48 (by decide), call⟩
    unfold u chainTake
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact ready
  rw [if_neg marker] at next
  have setup := next.then_tail image (by decide) (code.sourceSetup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.sourceCall _)
  refine ⟨_, _, ?_, rfl, ready.machineAddr, rfl, ready.slot 48 (by decide), call⟩
  iterate 3 refine Active.put ?_ _ _ (by decide)
  exact ready

theorem ChainReadCode.seedMissing (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+137) w m)
    (live : Active domain v w pc m) (zero : w 10 = 0) :
    PolicyOp.Answer text domain s v pc m false := by
  have check := code.sourceCheck rv w
  dsimp only at check
  rw [zero, if_pos (by rfl)] at check
  have next := hit.then_tail image (by decide) check
  have ready := (live.put 11 0 (by decide)).put 10 0 (by decide)
  exact ready.toFrame.answer layout image next rfl

theorem ChainReadCode.seedSize (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+137) w m)
    (live : Active domain v w pc m) (one : w 10 = 1) (size : readLE m 8 (base v+56) = len) :
    if len ≤ 32 then
      ∃ n u, Active domain v u pc m ∧ Link.AtPC text domain s n (start+197) u m
    else PolicyOp.Answer text domain s v pc m false := by
  have check := code.sourceCheck rv w
  dsimp only at check
  rw [one, if_neg (by change ¬ (1:Nat) = 0; decide)] at check
  have next := hit.then_tail image (by decide) check
  let r := put (put w 11 (rv.plus 1 0)) 10 (rv.plus 0 0)
  have ready : Active domain v r pc m := (live.put 11 1 (by decide)).put 10 0 (by decide)
  let u := put (put r 11 len) 12 32
  have current : Active domain v u pc m := (ready.put 11 len (by decide)).put 12 32 (by decide)
  have bound : Link.AtPC text domain s (fuel+3+3)
      (if len ≤ 32 then start+197 else start+143) u m := by
    apply next.then_segment image (by decide)
    rw [code.length, ready.slot 56 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) size ?_
    change Link.Reaches _ (if len ≤ 32 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i h
  · rw [if_pos h] at bound
    exact ⟨_, _, current, bound⟩
  rw [if_neg h] at bound
  exact current.toFrame.answer layout image (bound.then_tail image (by decide) (code.wide u)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
