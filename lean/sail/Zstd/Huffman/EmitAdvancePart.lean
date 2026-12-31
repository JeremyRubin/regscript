import Zstd.Huffman.EmitAdvancePartFinish

/-! Execute one visit to the current literal stream. A successful
    visit either finishes the request or returns to the dispatcher
    with a smaller request and the next stream selected. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

theorem part (old : ByteArray)
    (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+249) u m)
    (table : CodeTable domain m (u 18) work lookup log)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (space : PartSpace domain u m work base input idx left (min (u 8) available))
    (avail : u 17 = available) (live : 0 < u 8) (small : u 8 < 2^31)
    (limit : u 11 = 63) (bits : u 12 = 64) (offset : u 13 = 4096) (step : u 14 = 8) :
    PartResult domain u m s old idx total segment available left
      (partRead lookup log input left old (u 8) available) := by
  have entry := dispatch hit cur avail small
  unfold partRead
  dsimp only at entry ⊢
  generalize hn : min (u 8) available = n at entry space ⊢
  obtain ⟨k,v,ready,path⟩ := entry
  have ok : n ≤ available := by omega
  have desc := cur.take ok
  have apart := space.outputAway
  have same := ready.same
  by_cases zero : available = 0
  · rw [if_pos zero] at ready path
    have empty : n = 0 := by omega
    rw [empty] at hn path ready desc apart ⊢
    rw [Zstd.scalar]
    have stop : Link.AtPC Verifier.text domain s k
        (if v 15 = 0 then ZstdPC.emit+336 else ZstdPC.emit+335) v
        (takeRAM m (u 9) total available 0) := by
      rw [if_pos ready.count]
      exact path
    exact afterGroup stop desc hn small apart ready.kept (same 8 (by decide)) ready.source
      ready.count (by intro _; rw [ready.bits,zero])
      (same 10 (by decide)) (Nat.le_refl left) (output := old)
      ⟨rfl,by simp,by simp⟩ (fun i _ lo _ _ hi => takeRAM.outside _ _ _ _ _ i lo hi)
  rw [if_neg zero] at ready path
  obtain ⟨rows,room⟩ := space.reserve table cur ok ready
  have run := groups old path rows room ready.amount (by omega) (by omega)
    ready.bits ((same 11 (by decide)).trans limit) ((same 12 (by decide)).trans bits)
    ((same 13 (by decide)).trans offset) ((same 14 (by decide)).trans step)
  have compose {b : RAM} (keep : ∀ i, (i < v 10 ∨ v 10+n ≤ i) →
      (i < v 16+24 ∨ v 16+28 ≤ i) → b i = takeRAM m (u 9) total available n i) :
      PartOutside u m b idx n := by
    rw [same 10 (by decide),ready.source] at keep
    exact fun i dst lo ptr _ hi => (keep i dst ptr).trans (takeRAM.outside _ _ _ _ _ i lo hi)
  cases result : Zstd.scalar lookup log input left old n with
  | none =>
    rw [result] at run
    obtain ⟨j,w,a,keep,outside,bad⟩ := run
    exact partReject bad (ready.kept.group keep) (by rw [hn]; exact compose outside)
  | some result' =>
    obtain ⟨next,out⟩ := result'
    rw [result] at run
    obtain ⟨j,w,a,keep,_,dst,_,budget,read,written,outside,back⟩ := run
    have memory := compose outside
    rw [same 10 (by decide)] at dst written outside
    rw [ready.source] at read outside
    have after := desc.after budget read (fun i lo hi bits => outside i (by omega) bits)
    have width := (keep 15 (by decide)).trans ready.count
    rw [ready.amount,if_neg (by omega)] at back
    have check : Link.AtPC Verifier.text domain s j
        (if w 15 = 0 then ZstdPC.emit+336 else ZstdPC.emit+335) w a := by
      rw [if_neg (by omega)]
      exact back
    exact afterGroup check after hn small apart (ready.kept.group keep)
      ((keep 8 (by decide)).trans (same 8 (by decide)))
      ((keep 16 (by decide)).trans ready.source) width (by omega)
      dst budget written memory

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
