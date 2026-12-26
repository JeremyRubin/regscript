import ExecHashChainGuard
import ExecHashChainDebit

/-! All post-segment CHAIN checks precede both meter stores. On success
  the dispatch registers hold the exact packed widths and interval. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {valid : Nat → Nat → Prop} {s : Cpu} {v w : Registers}
  {m : RAM} {text : List Nat} {pc start fuel first len p : Nat} {parts : List Bytes}
  {packed stop : UInt8} {work : Work}

theorem ChainFeeCode.charge (code : ChainFeeCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+150) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1)
    (data : PolicyOp.VerifyMachine domain v m work)
    (count : readLE m 8 (base v+136) = parts.length) (cap : parts.length ≤ 64)
    (table : SegmentOp.Descriptors domain m (base v+184) parts valid)
    (packedEq : readLE m 1 (base v+104) = packed.toNat)
    (seedLen : readLE m 8 (base v+56) = len)
    (stopEq : readLE m 1 (base v+120) = stop.toNat)
    (firstEq : w 19 = first) (seedPtr : readLE m 8 (base v+48) = p) :
    let pre := parts.flatten.length
    let width := 1+packed.toNat/32
    let size := 1+packed.toNat%32
    let cost := Compute.chain pre parts.length width size (stop.toNat-first)
    if parts.length ≤ 62 ∧ pre+width+size ≤ 1024 ∧ len = size ∧ first ≤ stop.toNat then
      if cost ≤ work.remaining.toNat then
        let a := receipt v m (bodyCost work cost)
        ∃ u k, ChainArgs domain v u pc a parts.length first stop.toNat width size
          (pre+width+size) ∧ (first = stop.toNat → u 12 = p) ∧
          Link.AtPC text domain s k (if first = stop.toNat then start+333 else start+303) u a
      else PolicyOp.Answer text domain s v pc m false
    else PolicyOp.Answer text domain s v pc m false := by
  have checked := code.measure layout image hit active ok count cap table packedEq firstEq
  dsimp only
  by_cases limit : parts.length ≤ 62
  case neg =>
    rw [if_neg limit] at checked
    rw [if_neg (fun h => limit h.1)]
    exact checked
  rw [if_pos limit] at checked
  obtain ⟨_,_,current,field,index,number,sum,room,next⟩ := checked
  have guarded := code.validate layout image next current field index number sum
    (by omega) seedLen stopEq
  dsimp only at guarded
  split at guarded <;> rename_i legal
  case isFalse =>
    rw [if_neg (fun h => legal h.2)]
    exact guarded
  rw [if_pos ⟨limit,legal⟩]
  obtain ⟨_,_,args,num,ready⟩ := guarded
  have := stop.toNat_lt
  obtain ⟨_,live,price,left,priced⟩ := code.compute image ready args data num limit legal.1 (by omega)
  exact code.pay layout image priced live data (by omega) price left seedPtr

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
