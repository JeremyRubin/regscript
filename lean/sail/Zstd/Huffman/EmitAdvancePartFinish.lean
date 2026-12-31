import Zstd.Huffman.EmitAdvancePartMemory

/-! Consume the result of the inner groups. The stream-end test
    happens only if all available symbols were requested. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem partReject (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+347) v a)
    (kept : PartKept u v) (outside : PartOutside u m a idx (min (u 8) available)) :
    PartResult domain u m s old idx total segment available left none := by
  refine ⟨_,_,_,?_,rfl,outside,failed hit⟩
  intro i hi
  have eq := kept i hi
  simp at hi
  simp only [put,hi,↓reduceIte,eq]

theorem afterGroup (hit : Link.AtPC Verifier.text domain s fuel
      (if v 15 = 0 then ZstdPC.emit+336 else ZstdPC.emit+335) v a)
    (cur : Cursor domain a (u 9) idx (total-n) segment (available-n) next)
    (hn : min (u 8) available = n) (small : u 8 < 2^31)
    (apart : u 9+92 ≤ u 10 ∨ u 10+n ≤ u 9)
    (kept : PartKept u v) (count : v 8 = u 8) (src : v 16 = u 9+16 * idx)
    (width : v 15 = n) (empty : n = 0 → v 5 = available-n)
    (target : v 10 = u 10+n) (budget : next ≤ left)
    (written : Appended old output a (u 10) n) (outside : PartOutside u m a idx n) :
    PartResult domain u m s old idx total segment available left
      (if available-n = 0 ∧ next ≠ 0 then none else some (next,output)) := by
  have desc := kept 9 (by decide)
  have atV : Cursor domain a (v 9) idx (total-n) segment (available-n) next := by
    rw [desc]
    exact cur
  have path := advance hit atV (by rw [desc,src]) (by intro zero; exact empty (by omega))
    (by omega) (by omega)
  split at path <;> rename_i test
  · rw [if_pos test]
    obtain ⟨k,w,keep,bad⟩ := path
    exact partReject bad (kept.advance keep) (by rw [hn]; exact outside)
  rw [if_neg test]
  obtain ⟨k,w,done,back⟩ := path
  rw [count,width,desc] at back
  obtain ⟨index,size,length,avail,bits⟩ := cur.fields
  unfold PartResult
  dsimp only
  rw [hn]
  refine ⟨k,w,_,⟨kept.advance done.same,done.flag,
    by rw [done.remain,count,width],(done.same 10 (by decide)).trans target,
    done.avail,index,size,length,avail,bits,budget,?_,?_⟩,back⟩
  · exact written.same (fun i hi => advanceRAM.outside _ _ _ _ _ _ _ (by omega) (by omega))
  intro i dst low slot high top
  exact (advanceRAM.outside _ _ _ _ _ _ _ high top).trans (outside i dst low slot high top)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
