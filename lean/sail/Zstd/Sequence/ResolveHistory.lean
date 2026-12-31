import Zstd.Sequence.ResolveValue

/-! The recent offsets are three 32-bit distances in the decoder frame.
The signed loads agree with natural numbers on this range. The update
may yield zero when a repeat decrements distance one. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure RecentAt (domain : Nat → Prop) (m : RAM) (frame first second third : Nat) : Prop where
  fits : frame+36 < 2^64
  region : Mapped domain 12 (frame+24)
  one : readLE m 4 (frame+24) = first
  two : readLE m 4 (frame+28) = second
  three : readLE m 4 (frame+32) = third
  low : first < 2^31
  mid : second < 2^31
  high : third < 2^31

structure RecentSlot (domain : Nat → Prop) (m : RAM) (stack frame : Nat) : Prop where
  fits : stack+48 < 2^64
  slot : Mapped domain 8 (stack+16)
  ptr : readLE m 8 (stack+16) = frame+24

def ResolveKept (w r : Registers) := ∀ i, i ∉ [10,11,12,23] → r i = w i

def ResolveResult (domain : Nat → Prop) (s : Cpu) (limit frame : Nat) (w : Registers)
    (m : RAM) (next : Nat × Nat × Nat) : Prop :=
  ∃ fuel r z, fuel ≤ limit ∧ r 23 = next.1 ∧ ResolveKept w r ∧
    RecentAt domain z frame next.1 next.2.1 next.2.2 ∧
    (∀ i, i < frame+24 ∨ frame+36 ≤ i → z i = m i) ∧
    Link.AtPC text domain s fuel (ZstdPC.block+1182) r z

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m z : RAM}
  {fuel limit stack frame first second third d : Nat} {next : Nat × Nat × Nat}

theorem ResolveResult.pre (h : ResolveResult domain s limit frame t m next)
    (same : ResolveKept w t) : ResolveResult domain s limit frame w m next := by
  obtain ⟨n,r,a,steps,value,kept,history,outside,hit⟩ := h
  exact ⟨n,r,a,steps,value,fun i free => (kept i free).trans (same i free),history,outside,hit⟩

theorem RecentSlot.spill (h : RecentSlot domain m stack frame) (bits : Nat) :
    RecentSlot domain (storeLE m 8 (stack+40) bits) stack frame := by
  refine ⟨h.fits,h.slot,?_⟩
  exact (read_same 8 _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans h.ptr

theorem RecentAt.spill (h : RecentAt domain m frame first second third) (bits : Nat)
    (apart : stack+48 ≤ frame+24 ∨ frame+36 ≤ stack+40) :
    RecentAt domain (storeLE m 8 (stack+40) bits) frame first second third := by
  refine ⟨h.fits,h.region,?_,?_,?_,h.low,h.mid,h.high⟩
  · exact (read_same 4 _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans h.one
  · exact (read_same 4 _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans h.two
  · exact (read_same 4 _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans h.three

private theorem wordApart (m : RAM) (v : Nat) {a b : Nat} (apart : a+4 ≤ b ∨ b+4 ≤ a) :
    readLE (storeLE m 4 a v) 4 b = readLE m 4 b :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem lowWord {v : Nat} (small : v < 2^31) : rv.low (rv.signed 32 v) = v := by
  rw [show rv.signed 32 v = v from if_pos small]
  exact Nat.mod_eq_of_lt (by omega)

theorem RecentAt.install (h : RecentAt domain m frame first second third)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1179) w m) (ptr : w 10 = frame)
    (dist : w 23 = d) (small : d < 2^31) (time : fuel+3 ≤ limit) :
    ResolveResult domain s limit frame w m (d,first,third) := by
  let r := put w 11 (rv.signed 32 first)
  let a := storeLE m 4 (frame+24) d
  let b := storeLE a 4 (frame+28) first
  have := h.fits
  have := h.low
  refine ⟨fuel+3,r,b,time,dist,?_,?_,?_,?_⟩
  · intro i free
    simp at free
    simp only [r,put,free,↓reduceIte]
  · refine ⟨h.fits,h.region,?_,read_store _ _ _ _ (by omega),?_,small,h.low,h.high⟩
    · unfold b
      rw [wordApart _ _ (by omega)]
      exact read_store _ _ _ _ (by omega)
    unfold b a
    rw [wordApart _ _ (by omega),wordApart _ _ (by omega),h.three]
  · intro i outside
    unfold b a
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  apply hit.then_segment verifier_image (by decide)
  rw [resolveLinked.install,ptr,dist,
    show rv.plus frame 24 = frame+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus frame 28 = frame+28 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.region i (by omega) (by omega)) h.one ?_
  exact Link.Reaches.store (show rv.low d = d from Nat.mod_eq_of_lt (by omega))
    (Link.Reaches.store (lowWord h.low) (Link.Reaches.tail _ _ _ _))

theorem RecentAt.rotate (h : RecentAt domain m frame first second third)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1177) w m) (ptr : w 10 = frame)
    (dist : w 23 = d) (small : d < 2^31) (time : fuel+5 ≤ limit) :
    ResolveResult domain s limit frame w m (d,first,second) := by
  let r := put w 11 (rv.signed 32 second)
  let a := storeLE m 4 (frame+32) second
  have := h.fits
  have := h.mid
  have update : RecentAt domain a frame first second second := by
    refine ⟨h.fits,h.region,?_,?_,read_store _ _ _ _ (by omega),h.low,h.mid,h.mid⟩
    · exact (wordApart _ _ (by omega)).trans h.one
    exact (wordApart _ _ (by omega)).trans h.two
  have done : Link.AtPC text domain s (fuel+2) (ZstdPC.block+1179) r a := by
    apply hit.then_segment verifier_image (by decide)
    rw [resolveLinked.rotate,ptr,
      show rv.plus frame 28 = frame+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus frame 32 = frame+32 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => h.region i (by omega) (by omega)) h.two
      (Link.Reaches.store (lowWord h.mid) (Link.Reaches.tail _ _ _ _))
  have same : ResolveKept w r := by
    intro i free
    simp at free
    simp only [r,put,free,↓reduceIte]
  obtain ⟨n,v,b,steps,value,kept,history,outside,exit⟩ :=
    (update.install done ptr dist small time).pre same
  exact ⟨n,v,b,steps,value,kept,history,
    fun i free => (outside i free).trans (store_outside _ _ _ _ _ (by omega)),exit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
