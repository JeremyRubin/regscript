import Zstd.Huffman.InlinePartFinish
import Zstd.Huffman.InlineDispatch
import Zstd.Huffman.InlineGroups

/-! One visit to a stream in compressed_block. Both linked readers
    share the reservation and output contracts. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit.Inline

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

private theorem Dispatched.space (ready : Dispatched u v idx n left)
    (table : CodeTable domain m (u 18) work lookup log)
    (cur : Cursor domain m (u 2+96) idx total segment available left)
    (space : PartSpace domain (view u) m work base input idx left n) (ok : n ≤ available) :
    let b := takeRAM m (u 2+96) total available n
    CodeTable domain b (v 15) work lookup log ∧
      ∃ r, StreamSpace domain r b work base input left n ∧
        v 15 = r 18 ∧ v 11 = r 10 ∧ v 13 = r 16+16 := by
  let r := put (put (put (put (view u) 5 left) 15 n) 16 (u 2+96+16 * idx)) 17 n
  have projection : Emit.Dispatched (view u) r idx n left := by
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    simp at hi
    simp only [r,put,hi,↓reduceIte]
  obtain ⟨rows,room⟩ := space.reserve table cur ok projection
  intro b
  rw [ready.frame]
  exact ⟨rows,r,room,rfl,ready.dst,ready.stream⟩

private theorem Dispatched.after (ready : Dispatched u v idx n left)
    (keep : GroupKept v w) : Block.IterHeld u w := by
  intro i hi
  refine (keep i ?_).trans (ready.kept i hi)
  simp at hi
  simp [hi]

theorem part : Parts := by
  intro domain u m s idx total segment available left fuel work log base lookup input
    old hit table cur space stack slot avail openSlot live small bits offset
  have entry := dispatch hit cur avail openSlot small (by have := table.header; omega)
  unfold partRead
  dsimp only at entry ⊢
  generalize hn : min (u 10) available = n at entry space ⊢
  obtain ⟨k,v,ready,path⟩ := entry
  have ok : n ≤ available := by omega
  have desc := cur.take ok
  obtain ⟨rows,r,room,frame,target,ptr⟩ := ready.space table cur space ok
  have run := groups old path rows room frame target ptr ready.amount (by omega) (by omega)
    ready.bits ready.limit ((ready.kept 25 (by decide)).trans bits)
    ((ready.kept 20 (by decide)).trans offset) ready.step
  have compose {b : RAM} (keep : ∀ i, (i < v 11 ∨ v 11+n ≤ i) →
      (i < v 13+8 ∨ v 13+12 ≤ i) → b i = takeRAM m (u 2+96) total available n i) :
      PartOutside (view u) m b idx n := by
    rw [ready.dst,ready.stream] at keep
    exact fun i dst lo bits _ hi => (keep i dst bits).trans (takeRAM.outside _ _ _ _ _ i lo hi)
  cases result : Zstd.scalar lookup log input left old n with
  | none =>
    rw [result] at run
    obtain ⟨j,w,a,keep,outside,bad⟩ := run
    exact ⟨j,w,a,ready.after keep,by rw [hn]; exact compose outside,bad⟩
  | some result' =>
    obtain ⟨next,out⟩ := result'
    rw [result] at run
    obtain ⟨j,w,a,keep,_,dst,_,budget,read,written,outside,back⟩ := run
    have memory := compose outside
    rw [ready.dst] at dst written outside
    rw [ready.stream] at read outside
    have after := desc.after budget read (fun i lo hi bits => outside i (by omega) bits)
    rw [ready.amount,if_neg (by omega)] at back
    exact afterGroup back after hn small stack slot (ready.after keep)
      ((keep 10 (by decide)).trans ready.request) ((keep 13 (by decide)).trans ready.stream)
      ((keep 12 (by decide)).trans ready.count) dst budget written memory

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit.Inline
