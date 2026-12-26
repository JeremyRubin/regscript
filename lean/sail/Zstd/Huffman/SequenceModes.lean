import Zstd.Huffman.SequenceRoom

/-! The mode byte advances the sequence suffix cursor in the block
    frame. The work pointer is loaded even when reserved bits are set. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Mode (u t : Registers) (a : RAM) (input : ByteArray) (base n : Nat) : Prop
    extends Fixed u t where
  state : t 10 = u 10
  out : t 13 = u 13
  room : t 27 = u 14-n
  modes : t 20 = base+width input
  count : t 26 = number input
  work : t 9 = readLE a 8 (u 10)
  byte : t 14 = mode input

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u v t r : Registers}
  {a : RAM} {input : ByteArray} {base n count start table emit fuel : Nat}

private theorem modeValues (op : Alu) (t : Registers) (x y : Nat) :
    modeRegs op t x y 11 = op.plus (t 20) 1 ∧ modeRegs op t x y 18 = op.plus (t 18) (2^64-1) ∧
    modeRegs op t x y 12 = op.mask x 3 := ⟨rfl,rfl,rfl⟩

private theorem readModes (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : HasMode u t input base n) (present : width input < input.size)
    (hit : Link.AtPC text domain s fuel (start+149) t a) :
    ∃ r, Mode u r a input base n ∧ Link.AtPC text domain s (fuel+8)
      (if mode input%4 ≠ 0 then start+502 else start+157) r (advanced u a input base) := by
  have := h.top
  have := h.layout.top
  have := h.layout.fits 2
  let x := mode input
  let y := readLE a 8 (u 10)
  obtain ⟨cover,byte⟩ := h.load _ present
  have fixed : Fixed u (modeRegs rv t x y) := by
    refine ⟨regs.stack,?_⟩
    intro i q ne free
    have other : i ≠ 9 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 14 ∧ i ≠ 18 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [modeRegs,put,other,↓reduceIte]
    exact regs.kept i q ne free
  refine ⟨_,⟨fixed,regs.state,regs.out,regs.room,regs.modes,regs.count,rfl,rfl⟩,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.modes,regs.modes,regs.state,
    show rv.plus (base+width input) 0 = base+width input from Nat.mod_eq_of_lt (by omega),
    show rv.plus (u 10) 0 = u 10 from Nat.mod_eq_of_lt (h.layout.fits _)]
  refine Link.Reaches.load cover (show readLE _ _ _ = x from byte)
    (Link.Reaches.load h.frame (show readLE a 8 (u 10) = y from rfl) ?_)
  obtain ⟨ptr,len,reserved⟩ := modeValues rv t x y
  rw [regs.modes,show rv.plus (base+width input) 1 = base+width input+1 from
    Nat.mod_eq_of_lt (by omega)] at ptr
  rw [regs.left,show rv.plus (input.size-width input) (2^64-1) = input.size-width input-1 by
    simp only [rv,add]; omega] at len
  dsimp only
  rw [regs.stack,show rv.plus (sp u) 192 = sp u+192 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (sp u) 200 = sp u+200 from Nat.mod_eq_of_lt (by omega),reserved,
    show rv.mask x 3 = mode input%4 from lowKind _]
  apply Link.Reaches.store ptr
  apply Link.Reaches.store len
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem argValues (op : Alu) (t : Registers) (pc : Nat) :
    let r := put (tableArgs op t) 1 (address pc)
    r 11 = op.plus (t 2) 192 ∧ r 12 = op.plus (t 9) 0 ∧ r 13 = op.plus 0 0 ∧
    r 14 = op.right (t 14) 6 ∧ r 18 = op.plus (t 10) 0 ∧ r 8 = op.plus (t 13) 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem firstCall (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Mode u t a input base n)
    (hit : Link.AtPC text domain s fuel (start+157) t (advanced u a input base)) :
    ∃ k r, TableCall u r a (base+width input) n (number input) (mode input) start ∧
      Link.AtPC text domain s k table r (advanced u a input base) := by
  have := h.layout.top
  have := h.layout.fits 2
  have step := code.args rv t
  have setup := hit.then_tail image (by decide) step
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_,_,?_,call⟩
  have fixed : Fixed u (tableArgs rv t) := by
    refine ⟨regs.stack,?_⟩
    intro i q ne free
    have other : i ≠ 8 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 18 := by
      simp [volatile] at q
      simp [slots] at free
      omega
    simp only [tableArgs,put,other,↓reduceIte]
    exact regs.kept i q ne free
  obtain ⟨ptr,table,ll,which,frame,out⟩ := argValues rv t (start+165)
  rw [regs.stack] at ptr
  rw [regs.work] at table
  rw [regs.byte] at which
  rw [regs.state] at frame
  rw [regs.out] at out
  refine ⟨fixed.put (i := 1) (by decide) (by decide) _,rfl,regs.state,
    ptr.trans ?_,table.trans ?_,ll,which.trans ?_,frame.trans ?_,
    out.trans ?_,regs.work,regs.modes,regs.count,regs.room⟩
  · change (sp u+192)%2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  · change readLE a 8 (u 10)%2^64 = _
    exact Nat.mod_eq_of_lt (read_fits a 8 (u 10))
  · exact Nat.shiftRight_eq_div_pow _ _
  · change u 10%2^64 = _
    exact Nat.mod_eq_of_lt (h.layout.fits 10)
  change u 13%2^64 = _
  exact Nat.mod_eq_of_lt (h.layout.fits 13)

theorem many (code : CountCode (loadLinked text 0) start table)
    (image : Link.Image text) (h : Entry domain u v a input base n)
    (regs : Head u t input base n) (live : 0 < input.size)
    (hit : Link.AtPC text domain s fuel (start+135) t a) :
    Result text domain s start emit table u a input base n ((introHeader input (u 14-n)).map some) := by
  rw [introHeader.eq live]
  unfold Bad
  have parsed := parse code image h regs live hit
  split at parsed
  · rw [if_pos (by omega)]
    exact parsed
  obtain ⟨_,_,next,path⟩ := parsed
  have checked := checkRoom code image h next path
  split at checked
  · rw [if_pos (by omega)]
    exact checked
  obtain ⟨_,_,prepare,more⟩ := checked
  obtain ⟨t,ready,step⟩ := readModes code image h prepare (by omega) more
  split at step
  · rw [if_pos (by omega)]
    exact ⟨_,_,_,ready.toFixed,.inr rfl,.inl step⟩
  rw [if_neg (by omega)]
  exact ⟨by omega,rfl,rfl,rfl,by omega,by omega,by omega,firstCall code image h ready step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
