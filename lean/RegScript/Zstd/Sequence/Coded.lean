import RegScript.Zstd.Sequence.Cursors
import RegScript.Zstd.Sequence.Wire

/-! A compressed block may parse the sequence header before reading
    any literal. The quotas determine the available space even when
    a cursor will fail on a later request. -/
namespace RegScript.Zstd.Sequence

open LiteralSource

def codedBlock (window : Nat) (tail : ByteArray) (ss : List Segment) : Option Bytes :=
  match seqHeader seqOps bitRead tail (remaining ss) window initialSeq with
  | none => none
  | some none =>
    if remaining ss = window then (drain .empty ss).map ByteArray.data else none
  | some (some s) =>
    cursorLoop window s.input s.tables s.states s.left ss #[] (window-remaining ss)
      initialSeq.recent s.count

variable {input tail : ByteArray} {window : Nat} {tree : Huffman} {ss : List Segment}

theorem codedBlock.reject (bad : drain .empty ss = none) :
    codedBlock window tail ss = none := by
  unfold codedBlock
  cases seqHeader seqOps bitRead tail (remaining ss) window initialSeq with
  | none => rfl
  | some stream =>
    cases stream with
    | none => simp [bad]
    | some _ => exact cursorLoop_reject bad

/-- Full wire decoding of one resident block equals on-demand literal
    decoding with the sequence header and loop. No successful drain,
    valid header, or nonzero sequence count is assumed. -/
theorem wire_coded (backing : ∀ s ∈ ss, backed s)
    (read : wireReadLiterals bitRead input window none =
      (drain .empty ss).map (fun lit => (lit,some tree,tail))) :
    (runBlocks wire none window input {} #[] window 1).map Result.output =
      codedBlock window tail ss := by
  cases full : drain .empty ss with
  | none =>
    rw [full,Option.map_none] at read
    have whole : slice input 0 input.size = some input := by
      simp [slice,guard,ByteArray.extract_zero_size]
    simp [runBlocks,wire,readBlock,whole,read,codedBlock.reject full]
  | some lit =>
    rw [full,Option.map_some] at read
    have size : lit.size = remaining ss := by simpa using drain_size backing full
    rw [codedBlock,← size]
    cases header : seqHeader seqOps bitRead tail lit.size window initialSeq with
    | none =>
      rw [wire_reject read header]
      rfl
    | some stream =>
      cases stream with
      | none =>
        rw [wire_empty read header,full,Option.map_some]
      | some s =>
        obtain ⟨valid,indices⟩ := header_valid initial_valid (by rwa [wordRead_eq])
          (input := tail) (litCount := lit.size) (limit := window) (s := s)
        dsimp only
        rw [wire_resident read header,cursorLoop_backed valid indices backing,full]
        rfl

theorem codedBlock.missing (empty : le tail 0 1 = none) :
    codedBlock window tail ss = none := by
  have reject : seqHeader seqOps bitRead tail (remaining ss) window initialSeq = none := by
    by_cases fits : remaining ss ≤ window <;> simp [seqHeader,guard,fits,empty] <;> rfl
  rw [codedBlock,reject]

theorem codedBlock.zero (first : le tail 0 1 = some 0) :
    codedBlock window tail ss =
      if tail.size = 1 ∧ 0 < remaining ss ∧ remaining ss = window then
        (drain .empty ss).map ByteArray.data
      else none := by
  by_cases fits : remaining ss ≤ window
  · by_cases sole : tail.size = 1 ∧ 0 < remaining ss
    · simp [codedBlock,seqHeader,guard,fits,first,sole]
    rw [if_neg (fun good => sole ⟨good.1,good.2.1⟩)]
    simp [codedBlock,seqHeader,guard,fits,first,sole]
    rfl
  rw [if_neg (fun good => fits (Nat.le_of_eq good.2.2))]
  simp [codedBlock,seqHeader,guard,fits]
  rfl

/-- The count and the three table modes are checked before any
    table is built. A nonzero head can still encode a count of zero. -/
def codedIntro (tail : ByteArray) (room : Nat) : Option (Nat × Nat × ByteArray) := do
  let head ← le tail 0 1
  let (count,pos) ← seqCount tail head
  guard (0 < count ∧ count ≤ room/3)
  let modes ← le tail pos 1
  guard (modes%4 = 0)
  return (count,modes,tail.extract (pos+1) tail.size)

/-- Start a fresh block with no prior sequence tables. -/
def codedStart (input : ByteArray) (modes count : Nat) : Option SeqStream := do
  let (ll,tail) ← seqTable seqOps bitRead input (modes/64) 36 9 6 Wire.llDefault none
  let (off,tail) ← seqTable seqOps bitRead tail (modes/16%4) 32 8 5 Wire.ofDefault none
  let (ml,tail) ← seqTable seqOps bitRead tail (modes/4%4) 53 9 6 Wire.mlDefault none
  let left ← startBits tail
  let (l,o,m,left) ← three bitRead tail left ll.log off.log ml.log
  return ⟨tail,⟨ll,off,ml⟩,⟨l,o,m⟩,left,count⟩

variable {head : Nat}

theorem codedHeader (n window : Nat) (first : le tail 0 1 = some head) (many : head ≠ 0) :
    seqHeader seqOps bitRead tail n window initialSeq =
      (codedIntro tail (window-n)).bind fun (count,modes,bytes) =>
        (codedStart bytes modes count).map some := by
  by_cases fits : n ≤ window
  · simp only [seqHeader,codedIntro,codedStart,guard,if_pos fits,first,if_neg many,
      bind,pure,Option.bind_some,Option.bind_assoc,Option.map_bind,Option.map_some,Function.comp_def]
    rfl
  have fail (count : Nat) : ¬(0 < count ∧ count ≤ (window-n)/3) := by omega
  simp only [seqHeader,codedIntro,guard,if_neg fits,first,bind,pure,
    Option.bind_some,if_neg (fail _)]
  cases seqCount tail head <;> rfl

theorem codedBlock.nonzero (first : le tail 0 1 = some head) (many : head ≠ 0) :
    codedBlock window tail ss = (do
      let (count,modes,bytes) ← codedIntro tail (window-remaining ss)
      let s ← codedStart bytes modes count
      cursorLoop window s.input s.tables s.states s.left ss #[] (window-remaining ss)
        initialSeq.recent s.count) := by
  rw [codedBlock,codedHeader _ _ first many]
  cases codedIntro tail (window-remaining ss) with
  | none => rfl
  | some triple =>
    obtain ⟨count,modes,bytes⟩ := triple
    simp only [bind,Option.bind_some]
    cases codedStart bytes modes count <;> rfl

end RegScript.Zstd.Sequence
