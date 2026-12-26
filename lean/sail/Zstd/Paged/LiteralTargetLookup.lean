import Zstd.Paged.MatchLookupState
import Zstd.Paged.LiteralTargetVerifier

/-! Execute the one- and two-byte paths on the backing tape. The
    second load occurs only when the six-bit choice crosses a byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open RVSlot
open Match (Lookup)

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start i : Nat}

private theorem loadByte (st : o.Stored m) {k : Nat} (lt : k < o.tape.size) :
    readLE m 1 (o.start+k) = Zstd.byteAt o.tape k := by
  simp [readLE,st.bytes k lt]

private theorem TargetCode.finishLookup (code : TargetCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+67) t m)
    (late : ¬i < 64) (same : Lookup.dest.Held w t)
    (word : t 12 = (if shift i < 3 then Zstd.byteAt o.tape (offset i) else
      Zstd.byteAt o.tape (offset i) ||| (Zstd.byteAt o.tape (offset i+1) <<< 8)))
    (amount : t 13 = shift i) :
    ∃ k u, Lookup.dest.Held w u ∧ u 12 = o.slot i ∧
      Link.AtPC text domain s k (start+69) u m := by
  have small : t 12 < 65536 := by
    rw [word]
    split
    · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide : 256 < 65536)
    exact (RVSlot.pair (UInt8.toNat_lt _) (UInt8.toNat_lt _)).2
  obtain ⟨result,keep⟩ := Lookup.dest.extract_values (i := i) t word amount (by rwa [← word])
  refine ⟨_,_,same.trans keep,?_,hit.then_tail image (by decide) (code.result _ _)⟩
  rw [Output.slot,optimized,if_neg late]
  exact result

theorem TargetCode.scheduled (code : TargetCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+54) w m)
    (h : o.Layout domain) (st : o.Stored m) (ptr : w 19 = o.ptr) (threshold : w 22 = 3)
    (index : w 11 = i) (late : ¬i < 64) (live : i*2048 < o.size) :
    ∃ k u, Lookup.dest.Held w u ∧ u 12 = o.slot i ∧
      Link.AtPC text domain s k (start+69) u m := by
  have bound := h.room i live
  unfold width at bound
  rw [if_neg late] at bound
  have lo : offset i < o.tape.size := by split at bound <;> omega
  have := h.recordTop
  have := h.tapeTop
  have small := Nat.lt_of_lt_of_le live h.limit
  let a := Lookup.dest.access rv w o.start
  have tape : Link.AtPC text domain s (fuel+7) (start+61) a m := by
    apply hit.then_segment image (k := 7) (by decide)
    rw [code.tape,ptr,show rv.plus o.ptr 16 = o.ptr+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun p l b => h.record p (by omega) (by omega)) st.start
      (Link.Reaches.tail _ _ _ _)
  obtain ⟨addr,scale,saved⟩ := Lookup.dest.access_values w index late small
    (by omega : o.start + offset i < 2^64)
  change a 14 = o.start + offset i at addr
  let b := Lookup.dest.low rv a (Zstd.byteAt o.tape (offset i))
  obtain ⟨byte,amount,next,keep⟩ := Lookup.dest.low_values a (Zstd.byteAt o.tape (offset i)) scale small
  change Lookup.dest.low rv a (Zstd.byteAt o.tape (offset i)) 13 = shift i at amount
  have max : a 22 = 3 := (saved 22 (by decide)).trans threshold
  have read : Link.AtPC text domain s (fuel+10)
      (if shift i < 3 then start+67 else start+64) b m := by
    apply tape.then_segment image (k := 3) (by decide)
    rw [code.byte,addr,show rv.plus (o.start+offset i) 0 = o.start+offset i
      from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun p l b => h.tape p (by omega) (by omega)) (loadByte st lo) ?_
    dsimp only
    rw [amount,max]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases one : shift i < 3
  · rw [if_pos one] at read
    exact code.finishLookup image read late (saved.trans keep) (by rw [if_pos one]; exact byte) amount
  rw [if_neg one] at read bound
  have hi : offset i+1 < o.tape.size := by omega
  let word := Zstd.byteAt o.tape (offset i+1)
  have full : Link.AtPC text domain s (fuel+13) (start+67) (Lookup.dest.high rv b word) m := by
    apply read.then_segment image (k := 3) (by decide)
    rw [code.pair,show b 14 = o.start+offset i from next.trans addr,
      show rv.plus (o.start+offset i) 1 = o.start+(offset i+1) from
        (Nat.mod_eq_of_lt (by omega : o.start+offset i+1 < 2^64)).trans (Nat.add_assoc ..)]
    exact Link.Reaches.load (fun p l b => h.tape p (by omega) (by omega)) (loadByte st hi)
      (Link.Reaches.tail _ _ _ _)
  obtain ⟨pair,sh,same⟩ := Lookup.dest.high_values b byte (UInt8.toNat_lt _)
    (show word < 256 from UInt8.toNat_lt _)
  exact code.finishLookup image full late ((saved.trans keep).trans same)
    (by rw [if_neg one]; exact pair) (sh.trans amount)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
