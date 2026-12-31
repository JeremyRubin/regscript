import Zstd.Paged.LiteralAdvance
import Zstd.Paged.LiteralDispatch
import Zstd.Paged.LiteralGroups

/-! A single visit covers one active quota. On success it either
    completes the fragment or returns to the next quota. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Emit (Site CodeTable Cursor PartSpace takeRAM StreamSpace Appended PartOutside Visit Update advanceRAM Visits partRead)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {u v r w : Registers} {m a : RAM} {s : Cpu}
  {ptr idx total segment available left n fuel : Nat}
  {work log base next : Nat} {lookup : Nat → Option Zstd.Code}
  {input old output : ByteArray}

def view (u : Registers) := put (put u 8 (u 11)) 17 (u 14)

def site : Site where
  view := view
  kept := Preserved
  trans p q := fun i h => (q i h).trans (p i h)
  ready u _ := u 23 = 63 ∧ u 24 = 64 ∧ u 25 = 4096 ∧ u 27 = 8
  entry := ZstdPC.emit+98
  accept := ZstdPC.emit+206
  reject := ZstdPC.emit+347
  ok _ := True
  failed _ := True

private theorem Dispatched.space (ready : Dispatched u v idx n left)
    (table : CodeTable domain m (u 18) work lookup log)
    (cur : Cursor domain m (u 9) idx total segment available left)
    (space : PartSpace domain (view u) m work base input idx left n) (ok : n ≤ available) :
    let b := takeRAM m (u 9) total available n
    CodeTable domain b (v 18) work lookup log ∧
      ∃ r, StreamSpace domain r b work base input left n ∧
        v 18 = r 18 ∧ v 10 = r 10 ∧ v 13 = r 16 := by
  let r := put (put (put (put (view u) 5 left) 15 n) 16 (u 9+16 * idx)) 17 n
  have projection : Emit.Dispatched (view u) r idx n left := by
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    simp at hi
    simp only [r,put,hi,↓reduceIte]
  obtain ⟨rows,room⟩ := space.reserve table cur ok projection
  intro b
  rw [ready.kept 18 rfl]
  exact ⟨rows,r,room,rfl,ready.dst,ready.stream⟩

private theorem Dispatched.after (ready : Dispatched u v idx n left)
    (keep : GroupKept v w) : Preserved u w := by
  intro i hi
  refine (keep i ?_).trans (ready.kept i hi)
  simp [volatile] at hi
  simp
  omega

private theorem afterGroup (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.emit+184) v a)
    (cur : Cursor domain a (u 9) idx (total-n) segment (available-n) next)
    (hn : min (u 11) available = n) (small : u 11 < 2^31)
    (apart : u 9+92 ≤ u 10 ∨ u 10+n ≤ u 9)
    (setup : site.ready u m) (kept : Preserved u v) (count : v 11 = u 11)
    (src : v 13 = u 9+16 * idx) (width : v 12 = n)
    (target : v 10 = u 10+n) (budget : next ≤ left)
    (written : Appended old output a (u 10) n) (outside : PartOutside (view u) m a idx n) :
    Visit site domain s u m old idx total segment available left
      (if available-n = 0 ∧ next ≠ 0 then none else some (next,output)) := by
  have ptr := kept 9 rfl
  have atV : Cursor domain a (v 9) idx (total-n) segment (available-n) next := by
    rw [ptr]
    exact cur
  have path := advance hit atV (by rw [ptr,src]) (by omega) (by omega)
  split at path <;> rename_i test
  · rw [if_pos test]
    obtain ⟨k,w,keep,bad⟩ := path
    exact ⟨k,w,a,fun i hi => (keep i hi).trans (kept i hi),by
      change PartOutside (view u) m a idx (min (u 11) available) ∧ True ∧ _
      rw [hn]
      exact ⟨outside,trivial,bad⟩⟩
  rw [if_neg test]
  obtain ⟨k,w,keep,dst,remaining,avail,back⟩ := path
  rw [count,width,ptr] at back
  rw [count,width] at remaining
  let b := advanceRAM a (u 9) idx (total-n) segment (available-n)
  have kept' : Preserved u w := fun i hi => (keep i hi).trans (kept i hi)
  obtain ⟨index,size,length,quota,bits⟩ := cur.fields
  have update : Update (view u) m b idx total segment available left n next := by
    refine ⟨index,size,length,quota,bits,budget,?_⟩
    intro i loc low p high top
    exact (advanceRAM.outside _ _ _ _ _ _ _ high top).trans (outside i loc low p high top)
  have bytes : Appended old output b (u 10) n := by
    exact written.same (fun i hi => advanceRAM.outside _ _ _ _ _ _ _ (by omega) (by omega))
  refine ⟨k,w,b,kept',?_⟩
  simp only [show site.view u 8 = u 11 from rfl,hn]
  refine ⟨update,bytes,?_⟩
  split at back <;> rename_i last
  · rw [if_pos last]
    exact ⟨trivial,back⟩
  rw [if_neg last]
  obtain ⟨limit,bits,offset,step⟩ := setup
  exact ⟨⟨(kept' 23 rfl).trans limit,(kept' 24 rfl).trans bits,
    (kept' 25 rfl).trans offset,(kept' 27 rfl).trans step⟩,remaining,kept' 9 rfl,
    dst.trans target,kept' 18 rfl,avail,back⟩

theorem visits : Visits site domain := by
  intro s u m idx total width available left fuel work log base lookup input old r
    hit table cur space setup avail positive live small
  change 0 < u 11 at live
  change u 11 < 2^31 at small
  change u 14 = available at avail
  change CodeTable domain m (u 18) work lookup log at table
  change Cursor domain m (u 9) idx total width available left at cur
  change PartSpace domain (view u) m work base input idx left (min (u 11) available) at space
  change Visit site domain s u m old idx total width available left
    (partRead lookup log input left old (u 11) available)
  have entry := dispatch hit cur avail positive live small
  unfold partRead
  dsimp only at entry ⊢
  generalize hn : min (u 11) available = n at entry space ⊢
  obtain ⟨k,v,ready,path⟩ := entry
  have ok : n ≤ available := by omega
  have desc := cur.take ok
  obtain ⟨rows,p,room,frame,target,ptr⟩ := ready.space table cur space ok
  have constants : u 23 = 63 ∧ u 24 = 64 ∧ u 25 = 4096 ∧ u 27 = 8 := setup
  obtain ⟨limit,bits,offset,step⟩ := constants
  have run := groups old path rows room frame target ptr ready.amount (by omega) (by omega)
    ready.bits ((ready.kept 23 rfl).trans limit) ((ready.kept 24 rfl).trans bits)
    ((ready.kept 25 rfl).trans offset) ((ready.kept 27 rfl).trans step)
  have compose {b : RAM} (keep : ∀ i, (i < v 10 ∨ v 10+n ≤ i) →
      (i < v 13+24 ∨ v 13+28 ≤ i) → b i = takeRAM m (u 9) total available n i) :
      PartOutside (view u) m b idx n := by
    rw [ready.dst,ready.stream] at keep
    exact fun i dst lo bits _ hi => (keep i dst bits).trans (takeRAM.outside _ _ _ _ _ i lo hi)
  cases result : Zstd.scalar lookup log input left old n with
  | none =>
    rw [result] at run
    obtain ⟨j,w,a,keep,outside,bad⟩ := run
    refine ⟨j,w,a,ready.after keep,?_⟩
    change PartOutside (view u) m a idx (min (u 11) available) ∧ True ∧ _
    rw [hn]
    exact ⟨compose outside,trivial,bad⟩
  | some result' =>
    obtain ⟨next,out⟩ := result'
    rw [result] at run
    obtain ⟨j,w,a,keep,_,dst,_,budget,read,written,outside,back⟩ := run
    have memory := compose outside
    rw [ready.dst] at dst written outside
    rw [ready.stream] at read outside
    have apart : u 9+92 ≤ u 10 ∨ u 10+n ≤ u 9 := space.outputAway
    have after := desc.after budget read (fun i lo hi bits => outside i (by omega) bits)
    rw [ready.amount,if_neg (by omega)] at back
    exact afterGroup back after hn small apart setup (ready.after keep)
      ((keep 11 (by decide)).trans ready.request) ((keep 13 (by decide)).trans ready.stream)
      ((keep 12 (by decide)).trans ready.count) dst budget written memory

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
