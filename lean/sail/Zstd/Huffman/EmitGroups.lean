import Zstd.Huffman.EmitRefill
import Zstd.Huffman.EmitStream

/-! Execute every group selected from one active Huffman stream.
    Both short and full windows are tied to the same scalar reader. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v w : Registers} {m a : RAM} {s : Cpu}
  {input old output : ByteArray} {lookup : Nat → Option Zstd.Code}
  {work frame dst log n left used fuel : Nat}

variable {base : Nat}

private theorem RunResult.refilled {result : Option (Nat × ByteArray)}
    (h : RunResult domain v m s old left n result) (keep : RefillKept u v) :
    RunResult domain u m s old left n result := by
  have transfer {w : Registers} (kept : EmitKept v w) : EmitKept u w := by
    intro i free
    refine (kept i free).trans (keep i ?_)
    simp at free
    simp [free]
  have dst := keep 10 (by decide)
  have ptr := keep 16 (by decide)
  have count := keep 17 (by decide)
  cases result with
  | none =>
    obtain ⟨k,w,a,kept,outside,back⟩ := h
    rw [dst,ptr] at outside
    exact ⟨k,w,a,transfer kept,outside,back⟩
  | some result =>
    obtain ⟨next,out⟩ := result
    obtain ⟨k,w,a,kept,val,advanced,remain,small,read,bytes,outside,back⟩ := h
    rw [dst] at advanced bytes outside
    rw [ptr] at read outside
    rw [count] at remain back
    exact ⟨k,w,a,transfer kept,val,advanced,remain,small,read,bytes,outside,back⟩

private theorem oneGroup (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+263) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (space : StreamSpace domain u m work base input left n)
    (count : u 17 = n) (live : 0 < n) (small : n < 2^31)
    (value : u 5 = left) (limit : u 11 = 63) (bits : u 12 = 64)
    (offset : u 13 = 4096) (step : u 14 = 8) :
    RunResult domain u m s old left (min 5 n)
      (Zstd.scalar lookup log input left old (min 5 n)) := by
  have := space.fits
  obtain ⟨k,v,word,keep,entry⟩ :=
    refill hit limit step value space.small space.bound space.endPtr (by omega)
      (fun i lo hi => space.header i lo (by omega)) space.source space.bytes space.data
  have remain := (keep 17 (by decide)).trans count
  have rows : CodeTable domain m (v 18) work lookup log := by
    rw [keep 18 (by decide)]
    exact table
  have span : OutputSpan domain (v 18) work (v 10) (min 5 (v 17)) := by
    rw [keep 18 (by decide),keep 10 (by decide),remain]
    exact space.span.slice 0 _ (by omega)
  have slot : BitSlot domain m (v 16) (v 10) (min 5 (v 17)) left := by
    rw [keep 16 (by decide),keep 10 (by decide),remain]
    have := space.small
    have := space.outputAway
    exact ⟨space.fits,fun i lo hi => space.header i (by omega) (by omega),
      space.value,by omega,by omega⟩
  have run := chunkRun old entry rows span slot (by omega) (by omega)
    ((keep 12 (by decide)).trans bits) ((keep 13 (by decide)).trans offset) word
  rw [remain] at run
  exact run.refilled keep

private theorem appendResult {next : Nat} {middle : ByteArray} {result : Option (Nat × ByteArray)}
    (count : u 17 = n) (large : 5 < n) (apart : u 16+28 ≤ u 10 ∨ u 10+n ≤ u 16+16)
    (kept : EmitKept u v) (ptr : v 10 = u 10+5) (remain : v 17 = u 17-5)
    (bounded : next ≤ left) (written : Appended old middle a (u 10) 5)
    (stable : ∀ i, (i < u 10 ∨ u 10+5 ≤ i) → (i < u 16+24 ∨ u 16+28 ≤ i) → a i = m i)
    (tail : RunResult domain v a s middle next (n-5) result) :
    RunResult domain u m s old left n result := by
  have slot := kept 16 (by decide)
  cases result with
  | none =>
    obtain ⟨k,w,b,keep,outside,path⟩ := tail
    rw [ptr,slot] at outside
    exact ⟨k,w,b,fun i hi => (keep i hi).trans (kept i hi),
      fun i lo hi => (outside i (by omega) hi).trans (stable i (by omega) hi),path⟩
  | some result =>
    obtain ⟨left',out⟩ := result
    obtain ⟨k,w,b,keep,val,dst,cnt,less,read,bytes,outside,path⟩ := tail
    rw [ptr] at dst bytes outside
    rw [slot] at read outside
    have allBytes := written.join bytes (fun i lo => outside _ (by omega) (by omega))
    rw [Nat.add_sub_of_le (by omega : 5 ≤ n)] at allBytes
    rw [if_neg (by omega)] at path
    refine ⟨k,w,b,fun i hi => (keep i hi).trans (kept i hi),val,by omega,by omega,
      by omega,read,allBytes,fun i lo hi =>
        (outside i (by omega) hi).trans (stable i (by omega) hi),?_⟩
    rw [if_neg (by omega)]
    exact path

theorem groups (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+263) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (space : StreamSpace domain u m work base input left n)
    (count : u 17 = n) (live : 0 < n) (small : n < 2^31)
    (value : u 5 = left) (limit : u 11 = 63) (bits : u 12 = 64)
    (offset : u 13 = 4096) (step : u 14 = 8) :
    RunResult domain u m s old left n (Zstd.scalar lookup log input left old n) := by
  induction n using Nat.strongRecOn generalizing u m left old fuel with
  | ind n ih =>
    have one := oneGroup old hit table space count live small value limit bits offset step
    by_cases large : 5 < n
    · rw [Nat.min_eq_left (by omega)] at one
      have split := Zstd.scalar_append lookup log input left old 5 (n-5)
      rw [Nat.add_sub_of_le (by omega : 5 ≤ n)] at split
      rw [split]
      cases first : Zstd.scalar lookup log input left old 5 with
      | none =>
        rw [first] at one
        obtain ⟨k,v,a,keep,outside,done⟩ := one
        exact ⟨k,v,a,keep,fun i lo hi => outside i (by omega) hi,done⟩
      | some result =>
        obtain ⟨next,out⟩ := result
        rw [first] at one
        obtain ⟨k,v,a,keep,val,ptr,remain,bounded,read,bytes,outside,back⟩ := one
        rw [if_pos (by omega)] at back
        obtain ⟨space',rows⟩ := space.next table keep ptr (by omega) bounded read outside
        have rest := ih (n-5) (by omega) out back rows space' (by omega) (by omega) (by omega)
          val ((keep 11 (by decide)).trans limit) ((keep 12 (by decide)).trans bits)
          ((keep 13 (by decide)).trans offset) ((keep 14 (by decide)).trans step)
        exact appendResult count large space.outputAway keep ptr remain bounded bytes outside rest
    rw [Nat.min_eq_right (by omega)] at one
    exact one

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
