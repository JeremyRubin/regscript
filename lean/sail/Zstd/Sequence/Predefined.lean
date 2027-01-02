import Zstd.Sequence.Site

/-! Sequence-table mode zero delegates to the linked builder. It
    replaces the selected table and log without reading the input
    cursor or consuming any part of the sequence stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {w t : Registers} {m a : RAM}
  {s : Cpu} {fuel pc : Nat} {input : ByteArray}

private theorem defaultCapacity (i : Nat) :
    defaultLog i ≤ maxLog i ∧ 4 * 2^defaultLog i ≤ capacity i := by
  unfold capacity defaultLog maxLog
  split <;> decide

private theorem Site.location (site : Site domain w m input) :
    w 11+16 ≤ logAddress w ∧ logAddress w+4 ≤ w 12 := by
  have := site.index
  have := site.frame
  have := site.work
  unfold logAddress
  omega

private theorem Site.params (site : Site domain w m input) (mode : w 14 = 0) :
    Predefined domain w m := by
  have := site.room
  have := site.below
  have := site.above
  have := site.location
  have := site.dest
  have span : 0x1100 ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1b658 := rfl
  have loc : sp w = w 2-16 := rfl
  exact ⟨site.index, mode, by omega, fun i lo hi => site.stack i (by omega) (by omega),
    site.rom, .inl (by omega), by omega, .inr (by omega)⟩

private theorem Site.builder (site : Site domain w m input)
    (pre : Predefined domain w m) (args : BuilderCall w t) :
    Build.Frame domain t (defaultLog (w 13)) (defaultFreq (w 13)) ∧
    Build.Frequencies t (building w m) (defaultFreq (w 13)) := by
  have := site.room
  have := site.below
  have := site.above
  have := site.location
  have := site.dest
  have := (defaultCapacity (w 13)).2
  exact args.defaultFrame pre (by omega) (by omega)
    (fun i lo hi => site.stack i (by omega) (by omega)) (by omega)
    (fun i lo hi => site.table i lo (by omega)) (by omega) (.inl (by omega))
    (.inr (by omega)) (.inr (by omega))

private theorem Site.predefinedWrites (site : Site domain w m input)
    (args : BuilderCall w t)
    (outside : Build.Outside t (defaultLog (w 13)) (building w m) a) :
    (∀ i, sp w+8 ≤ i → i < w 2 → a i = building w m i) ∧
    Kept w m a ∧ readLE a 4 (logAddress w) = defaultLog (w 13) ∧
    readLE a 8 (w 11) = source w m ∧ readLE a 8 (w 11+8) = input.size := by
  have stack : t 2 = w 2-16 := args.stack
  have frame : Build.sp t = w 2-128 := by rw [Build.sp,stack,Nat.sub_sub]
  have table := args.table
  have := site.room
  have := site.above
  have := site.location
  have := (defaultCapacity (w 13)).2
  have keep (i : Nat) (free : i < w 2-320 ∨ w 2 ≤ i)
      (away : i < logAddress w ∨ logAddress w+4 ≤ i)
      (dest : i < w 12 ∨ w 12+capacity (w 13) ≤ i) : a i = m i := by
    rw [outside i (by omega) (by omega), building, saved,
      store_outside _ _ _ _ _ away, store_outside _ _ _ _ _ (by unfold sp; omega)]
  refine ⟨?_, fun i free _ => keep i free, ?_, ?_, ?_⟩
  · exact fun i lo hi => outside i (.inr (by unfold sp at lo; omega)) (.inl (by omega))
  · have small : defaultLog (w 13) < 256^4 := by unfold defaultLog; split <;> decide
    refine (read_same _ _ ?_).trans (read_store (saved w m) 4 _ _ small)
    exact fun i lo hi => outside i (.inr (by omega)) (.inl (by omega))
  · exact read_same _ _ fun i lo hi => keep i (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
  exact (read_same _ _ (fun i lo hi =>
    keep i (.inr (by omega)) (.inl (by omega)) (.inl (by omega)))).trans site.len

theorem Site.predefined (site : Site domain w m input) (link : w 1 = address pc)
    (mode : w 14 = 0) (hit : Link.AtPC text domain s fuel ZstdPC.table w m) :
    ∃ table, Zstd.wireBuildFse (defaultLog (w 13)) (defaultFreq (w 13)) = some table ∧
      Result domain w m pc input (some (table,input)) s := by
  have fits : address pc < 2^64 := link ▸ site.regs 1
  have pre := site.params mode
  obtain ⟨t,args,entry⟩ := zstdBuildFse hit pre
  obtain ⟨frame,data⟩ := site.builder pre args
  obtain ⟨k,u,a,table,same,back,outside,built,depth,entries,size⟩ :=
    frame.run data args.link entry
  obtain ⟨saved,keep,stored,ptr,len⟩ := site.predefinedWrites args outside
  obtain ⟨v,abi,ok,returned⟩ := zstdAfterBuildFse pre link args same saved (site.regs 2) fits back
  rw [Zstd.buildFse_eq] at built
  refine ⟨table,built,_,v,a,abi,returned,keep,ok,⟨by rw [depth]; exact size,?_⟩,
    stored.trans depth.symm,?_,Nat.le_refl _,?_,?_,len⟩
  · intro i e found
    rw [← args.table]
    exact entries i e found
  · rw [depth]; exact (defaultCapacity _).1
  · rw [Nat.sub_self,ByteArray.extract_zero_size]
  rw [Nat.add_sub_cancel]; exact ptr

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
