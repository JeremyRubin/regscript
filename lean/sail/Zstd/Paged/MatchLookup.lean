import Zstd.Paged.MatchLookupState

/-! Execute the one- and two-byte paths on the backing tape. The
    second load occurs only when the six-bit choice crosses a byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open RVSlot

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start i : Nat} {l : Lookup}

private theorem loadByte (st : o.Stored m) {k : Nat} (lt : k < o.tape.size) :
    readLE m 1 (o.start+k) = Zstd.byteAt o.tape k := by
  simp [readLE,st.bytes k lt]

private theorem LookupCode.finishLookup (code : LookupCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+l.start+17) t m)
    (late : ¬i < 64) (same : l.Held w t)
    (word : t (l.x+2) = (if shift i < 3 then Zstd.byteAt o.tape (offset i) else
      Zstd.byteAt o.tape (offset i) ||| (Zstd.byteAt o.tape (offset i+1) <<< 8)))
    (amount : t (l.x+3) = shift i) :
    ∃ k u, l.Held w u ∧ u (l.x+2) = o.slot i ∧
      Link.AtPC text domain s k (start+l.start+19) u m := by
  have small : t (l.x+2) < 65536 := by
    rw [word]
    split
    · exact Nat.lt_trans (UInt8.toNat_lt _) (by decide : 256 < 65536)
    exact (RVSlot.pair (UInt8.toNat_lt _) (UInt8.toNat_lt _)).2
  obtain ⟨result,keep⟩ := l.extract_values t word amount (by rwa [← word])
  refine ⟨_,_,same.trans keep,?_,hit.then_tail image (by decide) (code.result _ _ _)⟩
  rw [Output.slot,optimized,if_neg late]
  exact result

theorem LookupCode.scheduled (code : LookupCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+l.start+4) w m)
    (h : o.Layout domain) (st : o.Stored m) (ptr : w 18 = o.ptr) (threshold : w 23 = 3)
    (index : w (l.x+1) = i) (late : ¬i < 64) (live : i*2048 < o.size) :
    ∃ k u, l.Held w u ∧ u (l.x+2) = o.slot i ∧
      Link.AtPC text domain s k (start+l.start+19) u m := by
  have bound := h.room i live
  unfold width at bound
  rw [if_neg late] at bound
  have lo : offset i < o.tape.size := by split at bound <;> omega
  have := h.recordTop
  have := h.tapeTop
  have small := Nat.lt_of_lt_of_le live h.limit
  let a := l.access rv w o.start
  have tape : Link.AtPC text domain s (fuel+7) (start+l.start+11) a m := by
    apply hit.then_segment image (k := 7) (by decide)
    rw [code.tape,ptr,show rv.plus o.ptr 16 = o.ptr+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun p l b => h.record p (by omega) (by omega)) st.start
      (Link.Reaches.tail _ _ _ _)
  obtain ⟨addr,scale,saved⟩ := l.access_values w index late small
    (by omega : o.start + offset i < 2^64)
  change a (l.x+4) = o.start + offset i at addr
  let b := l.low rv a (Zstd.byteAt o.tape (offset i))
  obtain ⟨byte,amount,next,keep⟩ := l.low_values a (Zstd.byteAt o.tape (offset i)) scale small
  have max : a 23 = 3 := (saved 23 (by cases l <;> decide)).trans threshold
  have read : Link.AtPC text domain s (fuel+10)
      (if shift i < 3 then start+l.start+17 else start+l.start+14) b m := by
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
  have full : Link.AtPC text domain s (fuel+13) (start+l.start+17) (l.high rv b word) m := by
    apply read.then_segment image (k := 3) (by decide)
    rw [code.pair,show b (l.x+4) = o.start+offset i from next.trans addr,
      show rv.plus (o.start+offset i) 1 = o.start+(offset i+1) from
        (Nat.mod_eq_of_lt (by omega : o.start+offset i+1 < 2^64)).trans (Nat.add_assoc ..)]
    exact Link.Reaches.load (fun p l b => h.tape p (by omega) (by omega)) (loadByte st hi)
      (Link.Reaches.tail _ _ _ _)
  obtain ⟨pair,sh,same⟩ := l.high_values b byte (UInt8.toNat_lt _)
    (show word < 256 from UInt8.toNat_lt _)
  exact code.finishLookup image full late ((saved.trans keep).trans same)
    (by rw [if_neg one]; exact pair) (sh.trans amount)

theorem LookupCode.select (code : LookupCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+l.start) w m)
    (h : o.Layout domain) (st : o.Stored m) (ptr : w 18 = o.ptr) (threshold : w 23 = 3)
    (value : w l.x = pos) (live : pos < o.size) :
    ∃ k u, (∀ j, j ≤ l.x ∨ l.x+4 < j → u j = w j) ∧
      u (l.x+1) = pos/2048 ∧ u (l.x+2) = o.slot (pos/2048) ∧
      Link.AtPC text domain s k (start+l.start+19) u m := by
  obtain ⟨page,slot,hi,keep⟩ := l.prefix_values value (Nat.lt_of_lt_of_le live h.limit)
  have test : Link.AtPC text domain s (fuel+4)
      (if pos/2048 < 64 then start+l.start+19 else start+l.start+4) (l.prefix rv w) m := by
    apply hit.then_segment image (by decide)
    rw [code.first]
    dsimp only
    simp only [hi,show pos/131072 = 0 ↔ pos/2048 < 64 by omega]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases early : pos/2048 < 64
  · rw [if_pos early] at test
    exact ⟨_,_,keep,page,by rw [Output.slot,optimized,if_pos early]; exact slot,test⟩
  rw [if_neg early] at test
  obtain ⟨k,u,same,index,done⟩ := code.scheduled (l := l) image test h st
    ((keep 18 (by cases l <;> decide)).trans ptr)
    ((keep 23 (by cases l <;> decide)).trans threshold) page early (by omega)
  exact ⟨k,u,fun j free => (same j (by omega)).trans (keep j free),
    (same _ (.inl (Nat.le_refl _))).trans page,index,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
