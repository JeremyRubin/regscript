import ExecHashChainRead

/-! CHAIN selectors 0x31 through 0x3f select a register by subtracting
  0x31. They require an active loop before the source call. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte source take segments p len : Nat} {xs tail : Bytes}
  {seed digit stop packed : UInt8}

private theorem digitIndex (b : UInt8) :
    let sel := rv.mask (rv.plus b.toNat (2^64-49)) 255
    (sel ≤ 14 ↔ 0x31 ≤ b ∧ b ≤ 0x3f) ∧
      (0x31 ≤ b ∧ b ≤ 0x3f → sel = (b - 0x31).toNat) :=
  (show ∀ i : Fin 256,
    let b := UInt8.ofFin i
    let sel := rv.mask (rv.plus b.toNat (2^64-49)) 255
    (sel ≤ 14 ↔ 0x31 ≤ b ∧ b ≤ 0x3f) ∧
      (0x31 ≤ b ∧ b ≤ 0x3f → sel = (b - 0x31).toNat) by decide +kernel) b.toFin

private theorem digitFields (op : Alu) (w : Registers) (n : Nat) :
    let r := chainDigit op w n
    r 10 = op.plus 0 14 ∧ r 11 = op.mask (op.plus n (2^64-49)) 255 ∧ r 13 = n :=
  ⟨rfl, rfl, rfl⟩

private theorem digitTarget (a b : Nat) (r : Registers)
    (indexed : Prop) [Decidable indexed] (test : b ≤ a ↔ indexed) :
    Link.Reaches domain
      (if a < b then .tail (address (start+277)) r else .tail (address (start+258)) r) m
      ⟨address (if indexed then start+258 else start+277), r, m⟩ := by
  by_cases yes : indexed
  · rw [if_neg (Nat.not_lt_of_ge (test.mpr yes)), if_pos yes]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (Nat.lt_of_not_ge (fun h => yes (test.mp h))), if_neg yes]
  exact Link.Reaches.tail _ _ _ _

theorem ChainReadCode.selectDigit (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+253) w m)
    (live : Active domain v w pc m) (sel : readLE m 1 (base v+88) = digit.toNat) :
    if 0x31 ≤ digit ∧ digit ≤ 0x3f then
      ∃ t, Active domain v t pc m ∧ t 11 = (digit - 0x31).toNat ∧
        Link.AtPC text domain s (fuel+5) (start+258) t m
    else
      ∃ t, Active domain v t pc m ∧ t 1 = address (start+282) ∧ t 10 = v 10 ∧
        t 11 = digit.toNat ∧ t 12 = base v+1224 ∧ Link.AtPC text domain s (fuel+5+3+2) source t m := by
  let r := chainDigit rv w digit.toNat
  have low : r 10 = 14 := (digitFields rv w digit.toNat).1
  have adjusted : r 11 = rv.mask (rv.plus digit.toNat (2^64-49)) 255 :=
    (digitFields rv w digit.toNat).2.1
  have ready : Active domain v r pc m := by
    unfold r chainDigit
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact live
  have next : Link.AtPC text domain s (fuel+5)
      (if 0x31 ≤ digit ∧ digit ≤ 0x3f then start+258 else start+277) r m := by
    apply hit.then_segment image (by decide)
    rw [code.digit, live.slot 88 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) sel ?_
    change Link.Reaches _ (if r 10 < r 11 then .tail (address (start+277)) r
      else .tail (address (start+258)) r) _ _
    apply digitTarget (start := start) (r 10) (r 11) r (0x31 ≤ digit ∧ digit ≤ 0x3f)
    rw [low, adjusted]
    exact (digitIndex digit).1
  split <;> rename_i range
  · rw [if_pos range] at next
    exact ⟨r, ready, adjusted.trans ((digitIndex digit).2 range), next⟩
  rw [if_neg range] at next
  have setup := next.then_tail image (by decide) (code.plainSetup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.plainCall _)
  have selector : rv.plus (r 13) 0 = digit.toNat := by
    change (digit.toNat + 0) % 2^64 = digit.toNat
    exact Nat.mod_eq_of_lt (Nat.lt_trans digit.toNat_lt (by decide))
  refine ⟨_, ?_, rfl, ready.machineAddr, selector, ready.slot 1224 (by decide), call⟩
  iterate 4 refine Active.put ?_ _ _ (by decide)
  exact ready

theorem ChainReadCode.readIndexed (code : ChainReadCode (loadLinked text 0) start byte source take segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+258) w m) (live : Active domain v w pc m)
    (selector : w 11 = (digit - 0x31).toNat)
    (room : v 10+65 < 2^64) (mapped : Mapped domain 1 (v 10+65)) :
    if readLE m 1 (v 10+65) = 0 then PolicyOp.Answer text domain s v pc m false
    else
      ∃ t, Active domain v t pc m ∧ t 1 = address (start+264) ∧ t 10 = v 10 ∧
        t 11 = (digit - 0x31).toNat ∧ t 12 = base v+1224 ∧
        Link.AtPC text domain s (fuel+2+2+2) source t m := by
  let flag := readLE m 1 (v 10+65)
  let r := put w 10 flag
  have ready : Active domain v r pc m := live.put _ _ (by decide)
  have next : Link.AtPC text domain s (fuel+2)
      (if flag = 0 then start+401 else start+260) r m := by
    apply hit.then_segment image (by decide)
    rw [code.loop, live.machine, show rv.plus (v 10) 65 = v 10+65 from Nat.mod_eq_of_lt room]
    refine Link.Reaches.load mapped (rfl : readLE m 1 (v 10+65) = flag) ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split <;> rename_i test
  · rw [if_pos test] at next
    exact ready.toFrame.answer layout image next test
  rw [if_neg test] at next
  have setup := next.then_tail image (by decide) (code.indexedSetup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.indexedCall _)
  refine ⟨_, ?_, rfl, ready.machineAddr, ?_, ready.slot 1224 (by decide), call⟩
  · iterate 3 refine Active.put ?_ _ _ (by decide)
    exact ready
  exact selector

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
