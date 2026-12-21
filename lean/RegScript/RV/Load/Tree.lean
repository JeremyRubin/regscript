import RegScript.RV.Load.CodedInput

namespace RegScript.RVReadLiterals
open RV64 RestrictedC Zstd Zstd.LiteralSource

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem fresh_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+1) 84 s =
      if s 20 = 0 then execute a code k 127 s else execute a code k 85 s := by rfl

theorem prior_step (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+2) 154 s =
      .read 4 (a.plus (s 10) 8) fun log =>
        let n := a.signed 32 log
        let t := put s 10 n
        if n = 0 then execute a code k 128 t else execute a code k 156 t := by rfl

theorem Layout.saved {r : Registers} {f src left : Nat} (layout : Layout r f src left)
    (m : RAM) (kind bytes count size p : Nat) (lo : f ≤ p) (hi : p < f+640) :
    payloadMemory r m f src left kind bytes count size p =
      applyStores (Spill.saves r f spills) m p := by
  have := layout.stable
  have := layout.apart
  unfold payloadMemory countedMemory consume initialMemory
  repeat' rw [store_outside _ _ _ _ _ (by omega)]

/-- The table log at offset eight is the sentinel for tree reuse. -/
structure FrameLog (r : Registers) (m : RAM) (f log : Nat) : Prop where
  room : r 10+12 ≤ 2^64
  stack : r 10+12 ≤ f ∨ f+640 ≤ r 10+8
  reader : r 10+12 ≤ r 11 ∨ r 11+16 ≤ r 10+8
  literal : r 10+12 ≤ r 13 ∨ r 13+16 ≤ r 10+8
  stored : readLE m 4 (r 10+8) = log

theorem FrameLog.preserved {r : Registers} {m : RAM} {f log : Nat}
    (frame : FrameLog r m f log) (src left kind bytes count size : Nat) :
    readLE (payloadMemory r m f src left kind bytes count size) 4 (r 10+8) = log := by
  have := frame.reader
  have := frame.literal
  have := frame.stack
  refine Eq.trans (read_same _ _ ?_) frame.stored
  intro p lo hi
  unfold payloadMemory countedMemory consume initialMemory
  repeat' rw [store_outside _ _ _ _ _ (by omega)]
  apply Spill.untouched_byte (fields := spills)
  intro x hx
  have valid : ∀ x ∈ spills, x.2+8 ≤ 640 := by decide +kernel
  have := valid x hx
  omega

private theorem prior_missing {r s : Registers} {f src left kind bytes count size : Nat}
    {m : RAM} (k : Nat) (layout : Layout r f src left)
    (sp : s 2 = f) (frame : s 10 = r 10) (missing : FrameLog r m f 0)
    (same : ∀ i, fixed i → s i = r i) :
    let after := payloadMemory r m f src left kind bytes count size
    let run := (execute rv code (k+16) 154 s).drive after
    Returned r 0 run.1 ∧ run.2 = after := by
  intro after run
  have room := missing.room
  unfold run after
  rw [prior_step rv s (k+14), frame, show rv.plus (r 10) 8 = r 10+8 from
    Nat.mod_eq_of_lt (by omega), Trace.drive, missing.preserved]
  dsimp only
  rw [if_pos (show rv.signed 32 0 = 0 from rfl)]
  refine drive_return (s := put s 10 (rv.signed 32 0)) k layout.room layout.stack sp
    layout.ret layout.fits ?_ (layout.saved m kind bytes count size)
  intro i hi
  exact (if_neg (by unfold fixed at hi; omega : i ≠ 10)).trans (same i hi)

private theorem no_tree (payload tail : ByteArray) (kind format count : Nat)
    (prior : Option Huffman)
    (bad : (kind = 2 ∧ payload.size = 0) ∨ (kind = 3 ∧ prior = none)) :
    loadPayload payload tail kind format count prior = none := by
  rcases bad with ⟨fresh, empty⟩ | ⟨reuse, absent⟩
  · have rejected : nativeReadHuffman payload = none := by
      simp [nativeReadHuffman, le, guard, empty, failure]
    simp [loadPayload, fresh, zstdLiteralProgram, rejected]
  · simp [loadPayload, reuse, absent, zstdLiteralProgram]

/-- Neither an empty fresh-tree payload nor a request to reuse a missing
tree can start a literal stream, even when both size checks passed. -/
theorem drive_tree_error {r : Registers} {m : RAM} {f src : Nat} (k : Nat)
    (input : ByteArray) (prior : Option Huffman)
    (layout : Layout r f src input.size)
    (length : readLE m 8 (r 11+8) = input.size) (pointer : readLE m 8 (r 11) = src)
    (data : ∀ i < input.size, input[i]? = some (m (src+i))) :
    let kind := byteAt input 0 % 4
    let format := byteAt input 0 / 4 % 4
    let bytes := zstdLiteralProgram.compressedBytes format
    let size := compressed (little input 0 bytes) bytes
    (kind = 2 ∧ size = 0) ∨ (kind = 3 ∧ prior = none ∧ FrameLog r m f 0) →
    LiteralSource.load input (r 12) prior = none ∧
      Returned r 0 ((linked readLiteralsBytes (k+85) r).drive m).1 := by
  intro kind format bytes size bad
  unfold size bytes format at bad
  have coded : 1 < kind := by omega
  have result := drive_coded_load (k+7) input prior layout length pointer data coded
  dsimp only at result
  rw [show k+7+78 = k+85 by omega] at result
  generalize (linked readLiteralsBytes (k+85) r).drive m = run at result ⊢
  split at result
  case isFalse => exact result
  case isTrue valid =>
    obtain ⟨parser, j, s, after, budget, step, memory, _, sp, _, frame, _, _, _, _, extent, same⟩ := result
    rw [memory] at step
    constructor
    · refine parser.trans (no_tree _ _ _ _ _ _ ?_)
      rcases bad with ⟨fresh, empty⟩ | ⟨reuse, absent, _⟩
      · left
        refine ⟨fresh, ?_⟩
        rw [ByteArray.size_extract, empty]
        omega
      · exact .inr ⟨reuse, absent⟩
    rcases bad with ⟨fresh, empty⟩ | ⟨reuse, _, missing⟩
    · rw [if_pos fresh, show j = j-16+15+1 by omega, fresh_step, extent, empty, if_pos rfl] at step
      rewrite [step]
      exact (drive_reject (s := s) (j-16) layout.room layout.stack sp layout.ret layout.fits
        same (layout.saved m _ _ _ _)).1
    · rw [if_neg (show kind ≠ 2 by omega), show j = j-16+16 by omega] at step
      rewrite [step]
      exact (prior_missing (j-16) layout sp frame missing same).1

end RegScript.RVReadLiterals
