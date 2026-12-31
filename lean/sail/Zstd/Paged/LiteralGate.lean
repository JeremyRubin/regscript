import Zstd.Paged.LiteralVisitVerifier
import Zstd.Huffman.Queue

/-! Literal kinds zero and one select the raw and repeated paths.
    Both compressed kinds enter the prepared queue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (Descriptor)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem gate {tag : Nat} (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+76) u m)
    (desc : Descriptor domain (u 9)) (kind : readLE m 4 (u 9+8) = tag) (small : tag < 2^31)
    (dst : u 11+u 10 < 2^64) :
    let v := put (put u 12 tag) 10 (u 11+u 10)
    Preserved u v ∧ Link.AtPC Verifier.text domain s (fuel+3)
      (if tag = 0 then ZstdPC.emit+86 else ZstdPC.emit+79) v m := by
  intro v
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  refine ⟨?_,?_⟩
  · intro i hi
    simp [volatile] at hi
    have : i ≠ 10 ∧ i ≠ 12 := by omega
    simp only [v,put,this,↓reduceIte]
  apply hit.then_segment verifier_image (by decide)
  rw [code.gate,desc.addr 8 (by decide)]
  refine Link.Reaches.load (desc.slot 8 (by decide)) kind ?_
  rw [show rv.signed 32 tag = tag from if_pos small,
    show rv.plus (u 11) (u 10) = u 11+u 10 from Nat.mod_eq_of_lt dst]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem codedEntry (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+76) u m)
    (kind : ∃ tag, readLE m 4 (u 9+8) = tag ∧ 2 ≤ tag ∧ tag ≤ 3)
    (desc : Descriptor domain (u 9)) (avail : readLE m 4 (u 9+88) = available)
    (quota : available < 2^31) (small : u 20 < 2^31) (one : u 21 = 1)
    (dst : u 11+u 10 < 2^64) :
    ∃ v, Preserved u v ∧ v 10 = u 11+u 10 ∧ v 11 = u 20 ∧ v 14 = available ∧
      Link.AtPC Verifier.text domain s (fuel+7) (ZstdPC.emit+98) v m := by
  obtain ⟨tag,read,lo,hi⟩ := kind
  obtain ⟨held,entry⟩ := gate hit desc read (by omega) dst
  rw [if_neg (by omega)] at entry
  let w := put (put u 12 tag) 10 (u 11+u 10)
  have code : DispatchCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_paged_literal_dispatch
  have branch := code.kind rv w
  rw [show w 12 = tag from rfl,show w 21 = 1 from one,if_pos (by omega)] at branch
  have path := entry.then_tail verifier_image (by decide) branch
  let v := put (put w 14 available) 11 (u 20)
  refine ⟨v,?_,rfl,rfl,rfl,?_⟩
  · intro i quiet
    have same := held i quiet
    simp [volatile] at quiet
    have : i ≠ 11 ∧ i ≠ 14 := by omega
    exact (show v i = w i by simp only [v,put,this,↓reduceIte]).trans same
  change Link.AtPC _ _ _ _ _ w _ at path
  apply path.then_segment verifier_image (k := 3) (by decide)
  rw [code.coded,show w 9 = u 9 from rfl,show w 20 = u 20 from rfl,desc.addr 88 (by decide)]
  refine Link.Reaches.load (desc.slot 88 (by decide)) avail ?_
  rw [show rv.signed 32 available = available from if_pos quota,
    show rv.plus (u 20) 0 = u 20 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
