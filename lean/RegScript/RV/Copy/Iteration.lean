import RegScript.RV.Copy.Look
import RegScript.RV.Copy.Chunk
import RegScript.RV.Copy.Group

namespace RegScript.RVCopyLiterals
open RV64 Zstd

variable (exit : Nat → Nat → Registers → Trace)

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

private theorem finish_iteration {s : Registers} {mem : RAM}
    {ptr count n used left fuel k : Nat} (enough : k+6 ≤ fuel)
    (pos : s 5 = ptr) (pending : s 6 = count) (chunk : s 28 = n) (debit : s 29 = used)
    (record : ptr+28 ≤ 2^64) (small : count < 2^31) (le : n ≤ count) (fits : left < 2^31)
    (bits : readLE mem 4 (ptr+24) = left) :
    ∃ j t, k ≤ j ∧ (∀ i, i ∉ [6,7] → t i = s i) ∧
      if used ≤ left then
        (region rv exit fuel 135 s).drive mem =
          (region rv exit j (if count-n = 0 then 141 else 69) t).drive
            (storeLE mem 4 (ptr+24) (left-used)) ∧
        t 6 = count-n ∧ t 7 = sx 32 (left-used)
      else (region rv exit fuel 135 s).drive mem = (region rv exit j 153 t).drive mem := by
  by_cases ok : used ≤ left
  · obtain ⟨t, step, remaining, cursor, saved⟩ :=
      drive_debit exit (fuel-6) pos pending chunk debit record small le fits bits ok
    rw [show fuel-6+6 = fuel by omega] at step
    refine ⟨fuel-6, t, by omega, saved, ?_⟩
    rw [if_pos ok]
    exact ⟨step, remaining, cursor⟩
  · obtain ⟨t, step, _, saved⟩ :=
      drive_overdraw exit (fuel-2) pos debit record fits bits (by omega)
    rw [show fuel-2+2 = fuel by omega] at step
    refine ⟨fuel-2, t, by omega, fun i hi => saved i (by simp at hi; omega), ?_⟩
    rw [if_neg ok]
    exact step

/-- Read the reverse window, decode a group and check the total debit.
An overdraw reaches the failure exit with the written symbols intact.
A successful debit updates the cursor before continuing or returning
to the segment loop. -/
theorem drive_iteration {s : Registers} {mem : RAM} {tree : Huffman}
    {ptr base f work dst count left : Nat} (k : Nat) (input old : ByteArray)
    (pos : s 5 = ptr) (pending : s 6 = count) (cursor : s 7 = sx 32 left)
    (frame : s 11 = f) (target : s 12 = dst)
    (small : s 13 = 63) (bits : s 14 = 64) (offset : s 15 = 4096) (width : s 16 = 8)
    (record : ptr+28 ≤ 2^64) (buffer : base+input.size ≤ 2^64)
    (backed : left ≤ 8*input.size) (fits : left < 2^31)
    (nonempty : 0 < count) (bounded : count < 2^31)
    (header : f+12 ≤ 2^64) (space : work+9216 ≤ 2^64) (room : dst+min 5 count < 2^64)
    (frameAway : dst+min 5 count ≤ f ∨ f+12 ≤ dst)
    (tableAway : dst+min 5 count ≤ work+5120 ∨ work+9216 ≤ dst)
    (cursorAway : dst+min 5 count ≤ ptr+24 ∨ ptr+28 ≤ dst)
    (address : readLE mem 8 (ptr+16) = base) (remaining : readLE mem 4 (ptr+24) = left)
    (data : ∀ i < input.size, (mem (base+i)).toNat = byteAt input i)
    (logAt : readLE mem 4 (f+8) = tree.log) (workAt : readLE mem 8 f = work)
    (stored : TableAt mem work tree) (filled : Filled tree) :
    let n := min 5 count
    let run := (region rv exit (k+143) 69 s).drive mem
    ∃ j t after used output, k ≤ j ∧ n ≤ used ∧ used ≤ 11*n ∧ t 12 = dst+n ∧
      (∀ i, i ∉ [6,7,12,18,19,20,21,28,29,30,31] → t i = s i) ∧
      (∀ i, i < dst ∨ dst+n ≤ i → after i = mem i) ∧
      Appended old output after dst n ∧
      grouped (prepareTable tree.runs) tree.log input left old n =
        (if used ≤ left then some (left-used, output) else none) ∧
      if used ≤ left then
        run = (region rv exit j (if count-n = 0 then 141 else 69) t).drive
          (storeLE after 4 (ptr+24) (left-used)) ∧
        t 6 = count-n ∧ t 7 = sx 32 (left-used)
      else run = (region rv exit j 153 t).drive after := by
  intro n run
  obtain ⟨a, u, fuelA, window, aligned, keepA⟩ :=
    drive_look exit (k+94) input pos cursor small width (by omega) buffer backed
      (by omega) address data
  obtain ⟨b, v, fuelB, chunk, word, size, debit, limit, keepB⟩ :=
    drive_chunk exit (mem := mem) (a-13) ((keepA 6 (by decide)).trans pending)
      ((keepA 12 (by decide)).trans target) aligned nonempty bounded room
  rw [show a-13+13 = a by omega] at chunk
  have kept (i : Nat) (hi : i ∉ [7,18,19,20,21,28,29,30,31]) : v i = s i := by
    simp at hi
    exact (keepB i (by simp; omega)).trans (keepA i (by simp; omega))
  have group : 0 < n ∧ n ≤ 5 ∧ n ≤ count := by unfold n; omega
  obtain ⟨w, after, output, symbols, _, dstNext, low, high, keepC, outside, appended, model⟩ :=
    drive_group exit (b-15*n) old ((kept 11 (by decide)).trans frame)
      ((kept 12 (by decide)).trans target) limit word debit
      ((kept 14 (by decide)).trans bits) ((kept 15 (by decide)).trans offset)
      header space room frameAway tableAway group.1 group.2.1 logAt workAt stored filled
  rw [show b-15*n+15*n = b by omega] at symbols
  have atDebit : run = (region rv exit (b-15*n) 135 w).drive after :=
    window.trans (chunk.trans symbols)
  have same : readLE after 4 (ptr+24) = left :=
    (read_same _ _ fun i _ _ => outside i (by omega)).trans remaining
  obtain ⟨j, t, fuel, keepD, finish⟩ :=
    finish_iteration exit (fuel := b-15*n) (k := k) (used := w 29) (by omega)
      ((keepC 5 (by decide)).trans ((kept 5 (by decide)).trans pos))
      ((keepC 6 (by decide)).trans ((kept 6 (by decide)).trans pending))
      ((keepC 28 (by decide)).trans size) rfl record bounded group.2.2 fits same
  refine ⟨j, t, after, w 29, output, fuel, low, high,
    (keepD 12 (by decide)).trans dstNext, ?_, outside, appended, model, ?_⟩
  · intro i hi
    simp at hi
    exact (keepD i (by simp; omega)).trans
      ((keepC i (by simp; omega)).trans (kept i (by simp; omega)))
  · rw [atDebit]
    exact finish

end RegScript.RVCopyLiterals
