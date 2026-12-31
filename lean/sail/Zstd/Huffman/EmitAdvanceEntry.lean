import Zstd.Huffman.EmitAdvanceCall

/-! On the resident path the position update precedes the first
    cursor access. Both a fresh and a reused tree take this branch. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {u v t w : Registers} {m a : RAM} {s : Cpu}
  {base kind pos available fuel pc : Nat}

private theorem selectCoded (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.emit w m)
    (h : CodedResident domain w m base kind pos available) :
    ∃ v, Protected w v ∧ v 10 = base+pos ∧ v 9 = w 12 ∧ v 8 = w 13 ∧ v 18 = w 10 ∧
      Link.AtPC Verifier.text domain s (fuel+31) (ZstdPC.emit+238) v (advancedAt w m pos) := by
  have code : EntryCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_entry
  have transfer : TransferCode (loadLinked Verifier.text 0) ZstdPC.emit := zstd_emit_transfer
  have := h.separate
  have := h.bounds
  have := h.positive
  have := h.size
  have := h.coded
  have first := h.toCallStack.save hit
  rw [if_neg (by omega)] at first
  let r := put (put w 2 (sp w)) 20 1
  change Link.AtPC Verifier.text domain s (fuel+16) (ZstdPC.emit+16) r (saved w m) at first
  let t := init rv r 0
  have second : Link.AtPC Verifier.text domain s (fuel+22) (ZstdPC.emit+216) t (saved w m) := by
    apply first.then_segment verifier_image (k := 6) (by decide)
    rw [code.tape,show r 11 = w 11 from rfl,
      show rv.plus (w 11) 16 = w 11+16 from Nat.mod_eq_of_lt (by omega)]
    have tape : readLE (saved w m) 8 (w 11+16) = 0 :=
      (read_same _ _ fun i lo hi => h.toCallStack.keep m i (by omega)).trans h.tape
    refine Link.Reaches.load (fun i lo hi => h.output i (by omega) (by omega)) tape ?_
    dsimp only
    rw [if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  have len : t 8 = w 13 := Nat.mod_eq_of_lt (h.fits 13)
  have lit : t 9 = w 12 := Nat.mod_eq_of_lt (h.fits 12)
  have out : t 19 = w 11 := Nat.mod_eq_of_lt (h.fits 11)
  have frame : t 18 = w 10 := Nat.mod_eq_of_lt (h.fits 10)
  have signed : rv.signed 32 kind = kind := if_pos (by omega)
  let v := select rv t pos base kind
  have chosen : Link.AtPC Verifier.text domain s (fuel+29) (ZstdPC.emit+223) v (advancedAt w m pos) := by
    apply second.then_segment verifier_image (k := 7) (by decide)
    rw [code.resident,out,show rv.plus (w 11) 8 = w 11+8 from Nat.mod_eq_of_lt (by omega)]
    have position : readLE (saved w m) 4 (w 11+8) = pos :=
      (read_same _ _ fun i lo hi => h.toCallStack.keep m i (by omega)).trans h.posAt
    refine Link.Reaches.load (fun i lo hi => h.output i (by omega) (by omega)) position ?_
    rw [show rv.plus (w 11) 0 = w 11 from Nat.mod_eq_of_lt (h.fits 11)]
    have pointer : readLE (saved w m) 8 (w 11) = base :=
      (read_same _ _ fun i lo hi => h.toCallStack.keep m i (by omega)).trans h.baseAt
    refine Link.Reaches.load (fun i lo hi => h.output i lo (by omega)) pointer ?_
    rw [lit,h.literals.addr 8 (by decide)]
    have mode : readLE (saved w m) 4 (w 12+8) = kind :=
      (read_same _ _ fun i lo hi => h.toCallStack.keep m i (by omega)).trans h.mode
    refine Link.Reaches.load (h.literals.slot 8 (by decide)) mode ?_
    dsimp only
    rw [signed,len,show rv.plus pos (w 13) = w 13+pos by
      exact (Nat.mod_eq_of_lt (by omega : pos+w 13 < 2^64)).trans (Nat.add_comm _ _),
      show rv.low (w 13+pos) = w 13+pos from Nat.mod_eq_of_lt (by omega),if_neg (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have branch := transfer.rle rv v
  dsimp only at branch
  rw [show v 11 = kind from signed,show rv.plus 0 1 = 1 from rfl,if_pos (by omega)] at branch
  refine ⟨put v 12 1,⟨rfl,?_⟩,Nat.mod_eq_of_lt h.fitsDst,lit,len,frame,
    chosen.then_tail verifier_image (by decide) branch⟩
  intro i quiet ne free
  have other : i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 18 ∧
      i ≠ 19 ∧ i ≠ 20 := by simp [slots] at free; simp [volatile] at quiet; omega
  simp only [v,select,t,init,r,put,ne,other,↓reduceIte]

theorem codedEntry (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.emit w m)
    (h : CodedResident domain w m base kind pos available) :
    ∃ t, Entered w t base pos available ∧
      Link.AtPC Verifier.text domain s (fuel+37) (ZstdPC.emit+249) t (advancedAt w m pos) := by
  obtain ⟨r,regs,dst,lit,len,frame,path⟩ := selectCoded hit h
  have := h.separate
  have read : readLE (advancedAt w m pos) 4 (r 9+88) = available := by
    rw [lit]
    exact (read_same _ _ fun i lo hi => h.outside i (by omega) (by omega)).trans h.avail
  obtain ⟨t,avail,limit,bits,offset,step,same,done⟩ :=
    advanceEntry path (by rw [lit]; exact h.literals) read h.small
  refine ⟨t,⟨⟨(same 2 (by decide)).trans regs.stack,?_⟩,
    (same 18 (by decide)).trans frame,(same 9 (by decide)).trans lit,
    (same 10 (by decide)).trans dst,(same 8 (by decide)).trans len,
    avail,limit,bits,offset,step⟩,done⟩
  intro i quiet ne free
  refine (same i ?_).trans (regs.kept i quiet ne free)
  simp [volatile] at quiet
  simp
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
