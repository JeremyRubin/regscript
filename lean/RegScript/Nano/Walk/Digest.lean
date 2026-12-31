import RegScript.Nano.Walk.Sha

namespace RegScript.NanoBase.WalkSha
open ControlBranch CandidateProbe OperandFrame

private abbrev round (s : Sha256Core.State UInt32) (w : Vector UInt32 16) :=
  Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray

private def messageWords (xs : Bytes) (b : Nat) :=
  Sha256Frame.blockWords 0 Sha256Frame.bigWord (SizedSha.padded xs).toArray b

private theorem bigBits (xs : Bytes) (off : Nat) (j : Fin 32) :
    let b := fun i => xs[off+i]?.getD 0
    (Sha256Frame.bigWord (b 0) (b 1) (b 2) (b 3)).toBitVec.getLsbD j.val =
      (b (3-j.val/8)).toBitVec.getLsbD (j.val%8) := by
  let b := fun i => xs[off+i]?.getD 0
  have packed (a b c d : UInt8) : (Sha256Frame.bigWord a b c d).toBitVec =
      a.toBitVec ++ (b.toBitVec ++ (c.toBitVec ++ d.toBitVec)) := by
    simp only [Sha256Frame.bigWord,UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32]
    have pack := BitVec.setWidth_append_append_append_eq_shiftLeft_setWidth_or
      (b := a.toBitVec) (b' := b.toBitVec) (b'' := c.toBitVec) (b''' := d.toBitVec) (w'''' := 32)
    rw [BitVec.append_assoc', BitVec.append_assoc']
    simp [BitVec.shiftLeft_eq']
    simpa using! pack.symm
  change (Sha256Frame.bigWord (b 0) (b 1) (b 2) (b 3)).toBitVec.getLsbD j.val=_
  rw [packed]
  simp only [BitVec.getLsbD_append]
  have bound := j.isLt
  change (if j.val<24 then (if j.val<16 then (if j.val<8 then _ else _) else _) else _) =
      (b (3-j.val/8)).toBitVec.getLsbD (j.val%8)
  split
  · split
    · split
      · rw [show 3-j.val/8=3 by omega,show j.val%8=j.val by omega]
      · rw [show 3-j.val/8=2 by omega,show j.val%8=j.val-8 by omega]
    · rw [show 3-j.val/8=1 by omega,show j.val%8=j.val-16 by omega]
  · rw [show 3-j.val/8=0 by omega,show j.val%8=j.val-24 by omega]

private theorem compression_eq (f : Frame width) (xs : Bytes) (b : Nat)
    (bytes : ∀ i : Fin 512, chunk.get f i=((SizedSha.padded xs)[64*b+i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8)) :
    ShaBlock.compression (words f) =
      round (ShaBlock.unpack (bits (state.get f))) (messageWords xs b) := by
  have st : (⟨words f 0,words f 1,words f 2,words f 3,words f 4,words f 5,words f 6,words f 7⟩ :
      Sha256Core.State UInt32)=ShaBlock.unpack (bits (state.get f)) := by
    unfold ShaBlock.unpack
    congr 1 <;> first | exact stateWord f 0 | exact stateWord f 1 | exact stateWord f 2 |
      exact stateWord f 3 | exact stateWord f 4 | exact stateWord f 5 | exact stateWord f 6 | exact stateWord f 7
  have msg : ShaBlock.message (words f)=(messageWords xs b).toArray := by
    apply Array.ext
    · simp [ShaBlock.message]
    · intro i hi _
      have inside : i<16 := by simpa [ShaBlock.message] using hi
      apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [ShaBlock.message,Array.getElem_ofFn,messageWords,Sha256Frame.blockWords,
        Vector.getElem_toArray,Vector.getElem_ofFn,List.getElem?_toArray]
      rw [messageBit f ⟨i,inside⟩ ⟨j,hj⟩,bytes]
      have bit := bigBits (SizedSha.padded xs) (64*b+4*i) ⟨j,hj⟩
      dsimp only at bit
      rw [Nat.add_zero] at bit
      rw [bit]
      dsimp only
      rw [show 64*b+(32*i+8*(3-j/8)+j%8)/8=64*b+4*i+(3-j/8) by omega,
        show (32*i+8*(3-j/8)+j%8)%8=j%8 by omega]
  change Sha256Core.block _ _ _=_
  rw [msg,←st]; rfl

private theorem keep (dst : Layout k m) (f : Frame m) (v : Frame k) (j : Fin m)
    (off : dst.localPin j=none) : dst.put f v j=f j := by simp [Layout.put,off]

private theorem compress_preserves (w : Layout width m) (f g : Frame m)
    (ok : eval (.checked (compress w)) f=some g) (j : Fin m) (off : w.localPin j=none) : g j=f j := by
  change (compress w).evaluate f=some g at ok
  unfold compress at ok
  simp only at ok
  obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact keep _ _ _ _ off

abbrev ReadOnly (src : Layout n m) (wire : Nat → Fin 8 → Source n) (w : Layout width m) (len : Nat) :=
  ∀ pos, pos<len → ∀ bit j, wire pos bit=.pin j → w.localPin (src.pin j)=none

private theorem block_eq (src : Layout n m) (wire : Nat → Fin 8 → Source n) (w : Layout width m)
    (xs : Bytes) (b : Nat) (f : Frame m) (off : ReadOnly src wire w xs.length)
    (encoded : ∀ pos (h : pos<xs.length) (i : Fin 8), (wire pos i).read (src.get f)=xs[pos].toBitVec.getLsbD i.val) :
    ∃ g, eval (block src wire xs.length w b) f=some g ∧
      bits ((w.inside state).get g)=ShaBlock.encoding (round
        (ShaBlock.unpack (bits ((w.inside state).get f))) (messageWords xs b)) ∧
      ∀ j, w.localPin j=none → g j=f j := by
  let pinBits := fun i => (padded wire xs.length b i).read (src.get f)
  let h := (w.inside chunk).put f pinBits
  have sourceOff (i : Fin 512) (j : Fin n) (lane : padded wire xs.length b i=.pin j) :
      (w.inside chunk).localPin (src.pin j)=none := by
    dsimp only [padded] at lane
    split at lane
    · rename_i used
      simp [Layout.inside,off _ used _ _ lane]
    · contradiction
  have installed : run (src.load (w.inside chunk) (padded wire xs.length b) (List.finRange 512)) f=some h :=
    Layout.load_sources _ _ _ sourceOff _
  obtain ⟨g,done_,out⟩ := compress_eq w h
  have hbytes : chunk.get (w.get h)=pinBits := (w.inside chunk).get_put f pinBits
  have hstate : (w.inside state).get h=(w.inside state).get f := by
    funext i
    exact keep _ _ _ _ (embedding_before w state chunk separateState i)
  have value := compression_eq (w.get h) xs b (fun i => by rw [hbytes]; exact padded_eq _ _ _ encoded _ _)
  refine ⟨g,?_,?_,?_⟩
  · change (run _ f).bind _=_
    rw [installed]; exact done_
  · rw [out,value]
    change ShaBlock.encoding (round (ShaBlock.unpack (bits ((w.inside state).get h))) _) = _
    rw [hstate]
  · intro j free
    exact (compress_preserves _ _ _ done_ j free).trans (keep _ _ _ _ (by simp [Layout.inside,free]))

set_option maxRecDepth 4096 in
/-- The same physical compressor runs on every data and padding block.
This equality includes the entire message, its byte order and the
preservation of every caller pin outside the private workspace. -/
theorem digest_eq (src : Layout n m) (wire : Nat → Fin 8 → Source n) (w : Layout width m)
    (xs : Bytes) (f : Frame m) (off : ReadOnly src wire w xs.length)
    (encoded : ∀ pos (h : pos<xs.length) (i : Fin 8), (wire pos i).read (src.get f)=xs[pos].toBitVec.getLsbD i.val) :
    ∃ g, run (lower (digest src wire xs.length w)) f=some g ∧
      ShaMessage.decode (bits ((w.inside state).get g))=Hash.sha256 xs ∧
      ∀ j, w.localPin j=none → g j=f j := by
  let l := w.inside state
  let init := fun i : Fin 256 => (ShaBlock.encoding Sha256Frame.initial).getLsbD i.val
  let original := l.put f init
  have seeded : run (l.link (Product.constant init)) f=some original := by
    rw [Layout.link_eq,Product.constant_eq]; rfl
  let R := fun (g : Frame m) (s : Sha256Core.State UInt32) =>
    bits (l.get g)=ShaBlock.encoding s ∧ ∀ j, w.localPin j=none → g j=f j
  have start : R original Sha256Frame.initial := by
    constructor
    · rw [show l.get original=init from l.get_put ..]
      exact BitVec.eq_of_getLsbD_eq fun i hi => bits_at _ ⟨i,hi⟩
    · intro j free; exact keep _ _ _ _ (by simp [l,Layout.inside,free])
  have fold (bs : List Nat) (g : Frame m) (s : Sha256Core.State UInt32) (rel : R g s) :
      ∃ result, eval (bs.foldr (fun b tail => (block src wire xs.length w b).seq tail) (.action .skip)) g=some result ∧
        R result (bs.foldl (fun t b => round t (messageWords xs b)) s) := by
    induction bs generalizing g s with
    | nil => exact ⟨g,rfl,rel⟩
    | cons b bs ih =>
      have immutable (pos : Nat) (used : pos<xs.length) (i : Fin 8) :
          (wire pos i).read (src.get g)=(wire pos i).read (src.get f) := by
        cases lane : wire pos i with
        | literal _ => rfl
        | pin j => exact rel.2 _ (off pos used i j lane)
      obtain ⟨h,ran,val,keepAll⟩ := block_eq src wire w xs b g off
        (fun pos h i => (immutable pos h i).trans (encoded pos h i))
      rw [show bits ((w.inside state).get g)=ShaBlock.encoding s from rel.1,ShaBlock.unpack_encoding] at val
      obtain ⟨result,ranTail,holds⟩ := ih h _ ⟨val,fun j free => (keepAll j free).trans (rel.2 j free)⟩
      exact ⟨result,by simp only [List.foldr_cons,eval,ran,Option.bind_some,ranTail],holds⟩
  obtain ⟨g,done_,result,unchanged⟩ := fold (List.range (SizedSha.blocks xs.length)) original Sha256Frame.initial start
  refine ⟨g,?_,?_,unchanged⟩
  · rw [correct]
    change (run (l.link (Product.constant init)) f).bind _=_
    rw [seeded]; exact done_
  · change ShaMessage.decode (bits (l.get g))=_
    rw [result,ShaMessage.decode,ShaBlock.unpack_encoding]
    change _=Hash.sha256WithBlock round xs
    rw [Hash.sha256WithBlock_as_plan]
    simp only [Sha256Frame.process,List.map_id,id_eq]
    have sizes : (SizedSha.padded xs).toArray.size/64=SizedSha.blocks xs.length := by simp [SizedSha.size_padded]
    unfold messageWords
    change _=Sha256Frame.digestBytes ((List.range ((SizedSha.padded xs).toArray.size/64)).foldl _ _)
    rw [sizes]; rfl

end RegScript.NanoBase.WalkSha
