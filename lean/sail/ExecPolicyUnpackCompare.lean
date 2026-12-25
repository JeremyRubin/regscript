import ExecPolicyUnpackNumber
import ExecPolicyPairEqualFinish

/-! UNPACK accepts a signed representation only if its encoder
  reproduces the original bytes. Empty strings agree without an
  external call, and differing lengths fail before memcmp. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier WalkBatch.Preflight.Replay

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM}
  {pc policy fuel p decode encode len : Nat} {xs ys : Bytes} {x : UInt64}

private theorem price : priceRegs rv w len 10 = packFee len := by
  change rv.plus (rv.xor (rv.ltU len 9) 1) 1 = _
  change rv.plus (rv.xor (if len < 9 then 1 else 0) 1) 1 = _
  unfold packFee
  by_cases long : 8 < len
  · rw [if_pos long, if_neg (by omega)]
    rfl
  rw [if_neg long, if_pos (by omega)]
  rfl

private theorem Signed.resume (code : Signed (loadLinked text 0) policy decode encode)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (live : Live domain v w pc m) (word : w 18 = x.toNat)
    (size : readLE m 8 (base v+24) = xs.length)
    (ready : Ready s t (ptr (policy+1096))) (mem : Covers s m domain)
    (same : Restores w t) (equal : t 10 = 0 ↔ xs = ys) :
    Converted text domain s v pc policy m (packFee xs.length) (if xs = ys then some x else none) := by
  have held : Live domain v t pc m :=
    ⟨⟨live.stack, (same 2 (by decide) rfl).trans live.sp,
      fun i quiet sp outside => (same i (by rintro rfl; exact outside (by decide)) quiet).trans
        (live.fixed i quiet sp outside), live.stored⟩,
      (same 8 (by decide) rfl).trans live.machine, (same 9 (by decide) rfl).trans live.dest⟩
  have valid : Link.AtPC text domain s 1 (if t 10 ≠ 0 then policy+987 else policy+1097) t m := by
    apply image.segment (by decide) ready mem
    rw [code.test]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases ok : xs = ys
  · rw [if_pos ok]
    rw [if_neg (fun bad => bad (equal.mpr ok))] at valid
    let r := priceRegs rv t xs.length
    have next : Link.AtPC text domain s (1+5) (policy+1235) r m := by
      apply valid.then_segment image (by decide)
      rw [code.cost, held.offset 24 (by decide)]
      exact Link.Reaches.load (fun i lo hi => held.stack.mapped i (by omega) (by omega))
        size (.tail _ _ _ _)
    have final : Live domain v r pc m := by
      unfold r priceRegs
      iterate 4 refine Live.put ?_ _ _ (by decide)
      exact held
    exact ⟨_, _, final, price, (same 18 (by decide) rfl).trans word, next⟩
  rw [if_neg ok]
  rw [if_pos (mt equal.mp ok)] at valid
  exact held.toFrame.abort layout image valid

private theorem Signed.compare (code : Signed (loadLinked text 0) policy decode encode)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1091) w m)
    (saved : Saved domain v w pc m p xs.length) (word : w 18 = x.toNat)
    (size : readLE m 8 (base v+24) = xs.length)
    (first : SourceOp.Borrow domain m p xs) (second : SourceOp.Borrow domain m (base v+560) ys)
    (length : xs.length = ys.length) (nonzero : xs.length ≠ 0) :
    Link.ThroughMemory text domain (fun back => Converted text domain back v pc policy m
      (packFee xs.length) (if xs = ys then some x else none)) s := by
  have := first.room
  have args := code.args rv w
  rw [saved.offset 560 (by decide), saved.pointer, saved.size,
    show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega),
    show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)] at args
  let u := put (put (put (put w 10 (base v+560)) 11 p) 12 xs.length) 1 (address (policy+1096))
  have call : Link.AtPC text domain s (fuel+3+2) 49155 u m :=
    (hit.then_tail image (by decide) args).then_tail image (by decide)
      (Replay.direct_call code.target _)
  have abi : Link.CompareCall domain u (policy+1096) := by
    have n : u 12 = xs.length := rfl
    refine ⟨rfl, nonzero, ?_, ?_, Nat.le_of_lt first.room, first.mapped⟩
    · rw [n, length]; exact Nat.le_of_lt second.room
    rw [n, length]; exact second.mapped
  have live : Live domain v u pc m := by
    unfold u
    iterate 4 refine Live.put ?_ _ _ (by decide)
    exact saved.toLive
  refine .compare call abi ?_
  intro back t ready mem same result
  apply Link.ThroughMemory.done
  apply code.resume layout image live word size ready mem same
  have eq := result.equal
  change t 10 = 0 ↔ ∀ i < xs.length, readLE m 1 (base v+560 + i) = readLE m 1 (p + i) at eq
  rw [length] at eq
  exact eq.trans ((Pair.sameBytes second first length.symm).trans eq_comm)

theorem Signed.canonical (code : Signed (loadLinked text 0) policy decode encode)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+1089) w m)
    (saved : Saved domain v w pc m p xs.length) (word : w 18 = x.toNat)
    (size : readLE m 8 (base v+24) = xs.length)
    (first : SourceOp.Borrow domain m p xs) (second : SourceOp.Borrow domain m (base v+560) ys)
    (count : w 10 = ys.length) :
    Link.ThroughMemory text domain (fun back => Converted text domain back v pc policy m
      (packFee xs.length) (if xs = ys then some x else none)) s := by
  have check := code.check w
  rw [saved.size, count] at check
  by_cases length : xs.length = ys.length
  · rw [if_neg (by omega)] at check
    have next := hit.then_tail image (by decide) check
    have test := code.empty w
    rw [saved.size] at test
    by_cases empty : xs.length = 0
    · rw [if_pos empty] at test
      have out := (next.then_tail image (by decide) test).then_tail image (by decide) (code.zero w)
      have both : xs = ys :=
        (List.length_eq_zero_iff.mp empty).trans (List.length_eq_zero_iff.mp (length.symm.trans empty)).symm
      rw [if_pos both, empty]
      exact .done ⟨_, _, saved.toLive.put 10 1 (by decide), rfl, word, out⟩
    rw [if_neg empty] at test
    exact code.compare layout image (next.then_tail image (by decide) test) saved word size
      first second length empty
  rw [if_pos (by omega)] at check
  rw [if_neg (fun eq => length (congrArg List.length eq))]
  exact .done (saved.toFrame.abort layout image (hit.then_tail image (by decide) check))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
