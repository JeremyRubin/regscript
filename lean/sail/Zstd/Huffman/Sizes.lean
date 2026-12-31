import VerifierFetch
import Zstd.Huffman.SizesVerifier
import Zstd.Huffman.SizesState

/-! Check the linked range guards and install the cursor of the
    following sequence section. The two Huffman kinds differ only in
    whether this literal block starts with a new tree. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 150000

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {fuel : Nat}

theorem codedRAM.fields (h : Input domain w) (room : codedWidth (byte w m) ≤ w 12)
    (available : encodedSize w m ≤ codedLeft w m) :
    readLE (codedRAM w m) 4 (sp w+104) = kind (byte w m) ∧
    readLE (codedRAM w m) 4 (sp w+108) = decodedSize w m ∧
    readLE (codedRAM w m) 8 (sp w+192) = codedData w m+encodedSize w m ∧
    readLE (codedRAM w m) 8 (sp w+200) = codedLeft w m-encodedSize w m := by
  have := h.range
  have := decodedSize.bound w m
  have : codedData w m+codedLeft w m = w 11+w 12 := by unfold codedData codedLeft; omega
  let cursor := storeLE (codedCountRAM w m) 8 (sp w+192) (codedData w m+encodedSize w m)
  refine ⟨?_, ?_, ?_, read_store _ _ _ _ (by omega)⟩
  · refine Eq.trans (read_same (other := tagMem w m) _ _ ?_)
      (read_store _ _ _ _ (by unfold kind; omega))
    intro i lo hi
    unfold codedRAM codedCountRAM
    repeat rw [store_outside _ _ _ _ _ (by omega)]
  · refine Eq.trans (read_same (other := codedCountRAM w m) _ _ ?_)
      (read_store _ _ _ _ (by omega))
    intro i lo hi
    unfold codedRAM
    repeat rw [store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans (read_same (other := cursor) _ _ ?_) (read_store _ _ _ _ (by omega))
  exact fun _ lo hi => store_outside _ _ _ _ _ (by omega)

private theorem cursorValues (op : Alu) (t : Registers) :
    let a := encodedRegs op (decodedRegs op t)
    let r := codedCursor op a
    r 12 = op.plus (t 11) (t 16) ∧ r 9 = op.plus (r 12) (a 23) ∧
      r 18 = op.minus (a 6) (a 23) ∧ r 10 = t 10 ∧ r 13 = t 13 ∧ r 14 = t 14 ∧
      r 15 = t 15 ∧ r 19 = t 19 ∧ r 8 = decodedRegs op t 8 ∧ r 23 = a 23 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem cursorKept (op : Alu) (t : Registers) :
    let a := encodedRegs op (decodedRegs op t)
    a 2 = t 2 ∧ a 15 = t 15 ∧ codedCursor op a 11 = op.plus 0 2 :=
  ⟨rfl,rfl,rfl⟩

private theorem CodedHeader.complete (hdr : CodedHeader w t m) (h : Input domain w)
    (room : codedWidth (byte w m) ≤ w 12)
    (positive : 0 < decodedSize w m) (fits : decodedSize w m ≤ w 14)
    (available : encodedSize w m ≤ codedLeft w m) :
    CodedSizes w (codedCursor rv (encodedRegs rv (decodedRegs rv t))) m := by
  have fixed := codedCursor.fixed (encodedRegs.fixed (decodedRegs.fixed hdr.toFixed))
  have := h.range
  have : codedData w m+encodedSize w m < 2^64 := by
    unfold codedLeft at available
    unfold codedData
    omega
  obtain ⟨data,next,len,state,out,limit,mode,form,count,size⟩ := cursorValues rv t
  rw [hdr.data,hdr.width,show rv.plus (w 11) (codedWidth (byte w m)) = codedData w m from
    Nat.mod_eq_of_lt (by omega)] at data
  rw [data,hdr.size,show rv.plus (codedData w m) (encodedSize w m) =
    codedData w m+encodedSize w m from Nat.mod_eq_of_lt this] at next
  rw [hdr.left h room,hdr.size,subExact (by unfold codedLeft; omega) available] at len
  exact ⟨fixed,state.trans hdr.state,data,out.trans hdr.out,limit.trans hdr.limit,
    mode.trans hdr.mode,form.trans hdr.form,count.trans hdr.count,size.trans hdr.size,
    next,len,positive,fits,available⟩

variable {text : List Nat}

private theorem CodedHeader.check (code : SizesCode (loadLinked text 0) ZstdPC.block)
    (image : Link.Image text) (hdr : CodedHeader w t m) (h : Input domain w)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+60) t (tagMem w m)) :
    Link.AtPC text domain s (fuel+8)
      (if decodedSize w m = 0 ∨ w 14 < decodedSize w m then ZstdPC.block+502 else ZstdPC.block+68)
      (decodedRegs rv t) (codedCountRAM w m) := by
  have := h.top
  have := h.fits 2
  have := decodedSize.bound w m
  apply hit.then_segment image (k := 8) (by decide)
  rw [code.count]
  dsimp only
  rw [hdr.stack,hdr.count,show rv.plus (sp w) 108 = sp w+108 from Nat.mod_eq_of_lt (by omega),
    show rv.low (decodedSize w m) = decodedSize w m from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.store rfl
  simp only [hdr.reject h]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem SizesCode.run (code : SizesCode (loadLinked text 0) ZstdPC.block)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (ZstdPC.block+60) t (tagMem w m))
    (h : Input domain w) (hdr : CodedHeader w t m) (room : codedWidth (byte w m) ≤ w 12) :
    if decodedSize w m = 0 ∨ w 14 < decodedSize w m ∨ codedLeft w m < encodedSize w m then
      ∃ r, Fixed w r ∧ Link.AtPC text domain s (fuel+12) (ZstdPC.block+502) r (codedCountRAM w m)
    else
      ∃ r, CodedSizes w r m ∧ Link.AtPC text domain s (fuel+19)
        (if kind (byte w m) = 2 then ZstdPC.block+79 else ZstdPC.block+211) r (codedRAM w m) := by
  have beginSize := hdr.check code image h hit
  by_cases bad : decodedSize w m = 0 ∨ w 14 < decodedSize w m
  · rw [if_pos bad] at beginSize
    rw [if_pos (by omega)]
    have fail := beginSize.weaken 4
    rw [show 4+(fuel+8) = fuel+12 by omega] at fail
    exact ⟨_,decodedRegs.fixed hdr.toFixed,fail⟩
  rw [if_neg bad] at beginSize
  let a := encodedRegs rv (decodedRegs rv t)
  have check := code.size rv (decodedRegs rv t)
  dsimp only at check
  rw [hdr.left h room,hdr.size] at check
  by_cases short : codedLeft w m < encodedSize w m
  · rw [if_pos short] at check
    rw [if_pos (.inr (.inr short))]
    exact ⟨a,encodedRegs.fixed (decodedRegs.fixed hdr.toFixed),
      beginSize.then_tail image (by decide) check⟩
  rw [if_neg short] at check
  rw [if_neg (by omega)]
  have ready := beginSize.then_tail image (by decide) check
  have regs := hdr.complete h room (by omega) (by omega) (by omega)
  refine ⟨_,regs,?_⟩
  have := h.top
  have := h.fits 2
  apply ready.then_segment image (k := 7) (by decide)
  rw [code.cursor]
  dsimp only
  obtain ⟨stack,mode,two⟩ := cursorKept rv t
  rw [stack,hdr.stack,mode,hdr.mode,
    show rv.plus (sp w) 192 = sp w+192 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (sp w) 200 = sp w+200 from Nat.mod_eq_of_lt (by omega),
    two,show rv.plus 0 2 = 2 from rfl]
  refine Link.Reaches.store regs.next (Link.Reaches.store regs.len ?_)
  by_cases fresh : kind (byte w m) = 2
  · rw [if_pos fresh,if_neg (fun ne : kind (byte w m) ≠ 2 => ne fresh)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg fresh,if_pos fresh]
  exact Link.Reaches.tail _ _ _ _

theorem zstdSizes (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+60) t (tagMem w m))
    (h : Input domain w) (hdr : CodedHeader w t m) (room : codedWidth (byte w m) ≤ w 12) :
    if decodedSize w m = 0 ∨ w 14 < decodedSize w m ∨ codedLeft w m < encodedSize w m then
      ∃ r, Fixed w r ∧ Link.AtPC Verifier.text domain s (fuel+12) (ZstdPC.block+502) r (codedCountRAM w m)
    else
      ∃ r, CodedSizes w r m ∧ Link.AtPC Verifier.text domain s (fuel+19)
        (if kind (byte w m) = 2 then ZstdPC.block+79 else ZstdPC.block+211) r (codedRAM w m) :=
  SizesCode.run zstd_huffman_sizes verifier_image hit h hdr room

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
