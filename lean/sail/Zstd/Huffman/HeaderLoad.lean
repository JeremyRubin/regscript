import Zstd.Huffman.HeaderCode

/-! Appending each high byte extends the little-endian word. No
    address for an optional byte has to be mapped on a shorter form. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem lastByte (m : RAM) (p n : Nat) :
    readLE m (n+1) p = readLE m 1 (p+n) * 256^n + readLE m n p := by
  induction n generalizing p with
  | zero => simp [readLE]
  | succ n ih =>
    rw [readLE,ih,show readLE m (n+1) p = (m p).toNat + 256 * readLE m n (p+1) from rfl,
      Nat.pow_succ,
      show p+1+n = p+(n+1) by omega,Nat.mul_add,← Nat.mul_assoc (readLE m 1 _)]
    omega

private theorem joinByte (m : RAM) (p n : Nat) (small : n ≤ 4) :
    rv.join (rv.left (readLE m 1 (p+n)) (8*n)) (readLE m n p) = readLE m (n+1) p := by
  have scale : 2^(8*n) = 256^n := Nat.pow_mul 2 8 n
  have low : readLE m n p < 2^(8*n) := by rw [scale]; exact read_fits m n p
  have bound : readLE m 1 (p+n) <<< (8*n) < 2^64 := by
    rw [Nat.shiftLeft_eq,scale]
    have := read_fits m (n+1) p
    rw [lastByte] at this
    have cap : 256^(n+1) ≤ 256^5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  change ((readLE m 1 (p+n) <<< (8*n)) % 2^64) ||| readLE m n p = _
  rw [Nat.mod_eq_of_lt bound,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq,
    scale,lastByte m p n]

def CodedKept (u t : Registers) := ∀ i, i ∉ [5,6,7,17,28] → t i = u i

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {w u t : Registers}
  {m : RAM} {start fuel : Nat}

private theorem CodedHeaderCode.lowWord (code : CodedHeaderCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (enough : codedWidth (byte w m) ≤ w 12)
    (hit : Link.AtPC text domain s fuel (start+41) u (tagMem w m))
    (data : u 11 = w 11) (first : u 8 = byte w m)
    (width : u 16 = codedWidth (byte w m)) (form : u 19 = format (byte w m)) :
    ∃ t, CodedKept u t ∧ t 5 = 4*codedWidth (byte w m) ∧ t 17 = readLE m 3 (w 11) ∧
      Link.AtPC text domain s (fuel+9)
        (if format (byte w m) < 2 then start+53 else start+50) t (tagMem w m) := by
  have := codedWidth.bounds (byte w m)
  have := h.range
  let b := readLE m 1 (w 11+1)
  let c := readLE m 1 (w 11+2)
  refine ⟨codedLow rv u b c,?_,?_,?_,?_⟩
  · intro i free
    simp at free
    simp only [codedLow,put,free,↓reduceIte]
  · change rv.left (u 16) 2 = _
    rw [width]
    change (_ <<< 2) % 2^64 = _
    rw [Nat.shiftLeft_eq]; omega
  · change rv.join (rv.join (rv.left b 8) (u 8)) (rv.left c 16) = _
    have pair : rv.join (rv.left b 8) (u 8) = readLE m 2 (w 11) := by
      rw [first]
      exact joinByte m (w 11) 1 (by decide)
    rw [pair]
    change readLE m 2 (w 11) ||| _ = _
    rw [Nat.or_comm]
    exact joinByte m (w 11) 2 (by decide)
  obtain ⟨mb,vb⟩ := h.load (tagMem.scratch w m) 1 (by omega)
  obtain ⟨mc,vc⟩ := h.load (tagMem.scratch w m) 2 (by omega)
  apply hit.then_segment image (by decide)
  rw [code.low,data,form,show rv.plus 0 2 = 2 from rfl,
    show rv.plus (w 11) 1 = w 11+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 11) 2 = w 11+2 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load mb vb (Link.Reaches.load mc vc ?_)
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem CodedHeaderCode.fourBytes (code : CodedHeaderCode (loadLinked text 0) start)
    (image : Link.Image text) (h : Input domain w) (enough : codedWidth (byte w m) ≤ w 12)
    (hit : Link.AtPC text domain s fuel (start+41) u (tagMem w m))
    (data : u 11 = w 11) (first : u 8 = byte w m)
    (width : u 16 = codedWidth (byte w m)) (form : u 19 = format (byte w m)) :
    ∃ t, CodedKept u t ∧ t 5 = 4*codedWidth (byte w m) ∧
      t 17 = readLE m (min 4 (codedWidth (byte w m))) (w 11) ∧
      Link.AtPC text domain s (fuel+12) (start+53) t (tagMem w m) := by
  obtain ⟨v,same,scaled,word,path⟩ := code.lowWord image h enough hit data first width form
  by_cases short : format (byte w m) < 2
  · rw [if_pos short] at path
    have done := path.weaken 3
    rw [show 3+(fuel+9) = fuel+12 by omega] at done
    exact ⟨v,same,scaled,by rw [codedWidth,if_pos short]; exact word,done⟩
  rw [if_neg short] at path
  have long : 4 ≤ codedWidth (byte w m) := by rw [codedWidth,if_neg short]; omega
  have := h.range
  have base := (same 11 (by decide)).trans data
  obtain ⟨covered,val⟩ := h.load (tagMem.scratch w m) 3 (by omega)
  refine ⟨codedExtend rv v 6 24 (readLE m 1 (w 11+3)),?_,scaled,?_,?_⟩
  · intro i free
    have old := same i free
    simp at free
    simp only [codedExtend,put,free,↓reduceIte,old]
  · rw [Nat.min_eq_left long]
    change rv.join (rv.left (readLE m 1 (w 11+3)) 24) (v 17) = _
    rw [word]
    exact joinByte m (w 11) 3 (by decide)
  apply path.then_segment image (k := 3) (by decide)
  rw [code.fourth,base,show rv.plus (w 11) 3 = w 11+3 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load covered val (Link.Reaches.tail _ _ _ _)

private theorem codedBits.values (op : Alu) (v : Registers) :
    let t := codedBits op v
    CodedKept v t ∧ t 5 = v 5 ∧ t 6 = op.plus (v 5) (2^64-2) ∧ t 17 = v 17 := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i free
  simp at free
  simp only [codedBits,put,free,↓reduceIte]

private theorem codedSub (k : Nat) (bound : 3 ≤ k ∧ k ≤ 5) :
    rv.plus (4*k) (2^64-2) = 4*k-2 := by
  change add _ _ = _
  unfold add
  omega

private theorem codedWord (k : Nat) (bound : k ≤ 5) : rv.addWord k 0 = k := by
  change addw k 0 = _
  rw [addw,Nat.add_zero,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]

private theorem CodedHeaderCode.select {n : Nat}
    (code : CodedHeaderCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+53) t m) (width : t 16 = n)
    (bound : 3 ≤ n ∧ n ≤ 5) (scaled : t 5 = 4*n) :
    ∃ r, CodedKept t r ∧ r 5 = 4*n ∧ r 6 = 4*n-2 ∧ r 17 = t 17 ∧
      Link.AtPC text domain s (fuel+4) (if n ≠ 5 then start+60 else start+57) r m := by
  obtain ⟨held,v5,v6,v17⟩ := codedBits.values rv t
  rw [scaled,codedSub n bound] at v6
  refine ⟨_,held,v5.trans scaled,v6,v17,?_⟩
  have step := code.bits rv t
  dsimp only at step
  rw [width,codedWord n bound.2,show rv.plus 0 5 = 5 from rfl] at step
  apply hit.then_segment image (by decide)
  rw [step]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem CodedHeaderCode.finalByte {n : Nat}
    (code : CodedHeaderCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Input domain w) (enough : n ≤ w 12) (bound : n ≤ 5)
    (hit : Link.AtPC text domain s fuel (if n ≠ 5 then start+60 else start+57) t (tagMem w m))
    (data : t 11 = w 11) (word : t 17 = readLE m (min 4 n) (w 11)) :
    ∃ r, CodedKept t r ∧ r 5 = t 5 ∧ r 6 = t 6 ∧ r 17 = readLE m n (w 11) ∧
      Link.AtPC text domain s (fuel+3) (start+60) r (tagMem w m) := by
  by_cases short : n ≠ 5
  · rw [if_pos short] at hit
    rw [Nat.min_eq_right (by omega)] at word
    have done := hit.weaken 3
    rw [Nat.add_comm] at done
    exact ⟨t,fun _ _ => rfl,rfl,rfl,word,done⟩
  rw [if_neg short] at hit
  have := h.range
  obtain ⟨covered,val⟩ := h.load (tagMem.scratch w m) 4 (by omega)
  refine ⟨codedExtend rv t 7 32 (readLE m 1 (w 11+4)),?_,rfl,rfl,?_,?_⟩
  · intro i free
    simp at free
    simp only [codedExtend,put,free,↓reduceIte]
  · rw [Nat.min_eq_left (by omega)] at word
    change rv.join (rv.left (readLE m 1 (w 11+4)) 32) (t 17) = _
    rw [word,show n = 5 by omega]
    exact joinByte m (w 11) 4 (by decide)
  apply hit.then_segment image (by decide)
  rw [code.fifth,data,show rv.plus (w 11) 4 = w 11+4 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load covered val (Link.Reaches.tail _ _ _ _)

theorem CodedHeaderCode.run (code : CodedHeaderCode (loadLinked text 0) start)
    (entry : EntryCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : Input domain w)
    (coded : 1 < kind (byte w m)) (enough : codedWidth (byte w m) ≤ w 12) :
    ∃ t, CodedHeader w t m ∧ Link.AtPC text domain s (fuel+45) (start+60) t (tagMem w m) := by
  have bound := codedWidth.bounds (byte w m)
  obtain ⟨fixed,width,path⟩ := entry.codedHeader image hit h (by omega) coded
  rw [if_neg (Nat.not_lt_of_le enough)] at path
  obtain ⟨v,keep,scaled,word,low⟩ := code.fourBytes image h enough path rfl rfl width (formatEq _)
  obtain ⟨r,hold,five,six,matchWord,selected⟩ :=
    code.select image low ((keep 16 (by decide)).trans width) bound scaled
  obtain ⟨t,last,t5,t6,packed,done⟩ := code.finalByte image h enough bound.2 selected
    ((hold 11 (by decide)).trans (keep 11 (by decide))) (matchWord.trans word)
  have same : CodedKept (entropy rv (tagged w m)) t :=
    fun i free => (last i free).trans ((hold i free).trans (keep i free))
  have kept := fixed.keep (u := t) (by
    intro i quiet
    simp [volatile] at quiet
    exact same i (by simp; omega))
  exact ⟨t,⟨kept,same 10 (by decide),same 11 (by decide),same 12 (by decide),same 13 (by decide),
    same 14 (by decide),same 8 (by decide),(same 15 (by decide)).trans (lowKind _),
    (same 16 (by decide)).trans width,packed,(same 19 (by decide)).trans (formatEq _),
    t5.trans five,t6.trans six⟩,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
