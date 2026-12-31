import Zstd.Build.DefaultFrame
import Zstd.Build.First

/-! Mode zero for the first literal-length table. The two real calls
    return to compressed_block with all 64 entries and their log written.
    Neither the input cursor nor any other block-local byte is changed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure FirstDefault (w : Registers) (m a : RAM) (table : Zstd.Table) : Prop where
  wire : Zstd.wireBuildFse 6 Zstd.Wire.llDefault = some table
  depth : table.log = 6
  entries : Build.TableAt (readLE m 8 (w 10)) a table
  log : readLE a 4 (w 10+12) = table.log
  keep : ∀ i, (i < sp w-128 ∨ sp w ≤ i) → (i < w 10+12 ∨ w 10+16 ≤ i) →
    (i < readLE m 8 (w 10) ∨ readLE m 8 (w 10)+256 ≤ i) → a i = tableRAM w m i

variable {domain : Nat → Prop} {w t u : Registers} {m a : RAM} {s : Cpu} {fuel pc : Nat}

private theorem FirstTable.defaultWrites (call : FirstTable w m t ZstdPC.block)
    (input : Input domain w) (space : FirstStorage domain w m)
    (args : Table.BuilderCall t u)
    (outside : Build.Outside u 6 (Table.building t (tableRAM w m)) a) :
    (∀ i, Table.sp t+8 ≤ i → i < t 2 → a i = Table.building t (tableRAM w m) i) ∧
    readLE a 4 (w 10+12) = 6 ∧
    ∀ i, (i < sp w-128 ∨ sp w ≤ i) → (i < w 10+12 ∨ w 10+16 ≤ i) →
      (i < readLE m 8 (w 10) ∨ readLE m 8 (w 10)+256 ≤ i) → a i = tableRAM w m i := by
  have := input.top
  have := space.room
  have := space.frame
  have := space.above
  have := space.work
  have := call.stack
  have table := args.table.trans call.table
  have stack : Table.sp t = sp w-16 := by rw [Table.sp,call.stack]
  have frame : Build.sp u = sp w-128 := by rw [Build.sp,args.stack,stack,Nat.sub_sub]
  have log : Table.logAddress t = w 10+12 := by rw [Table.logAddress,call.state,call.ll]
  have := args.stack
  refine ⟨?_,?_,?_⟩
  · exact fun i lo hi => outside i (.inr (by omega)) (.inl (by omega))
  · refine (read_same _ _ ?_).trans
      (read_store (Table.saved t (tableRAM w m)) 4 _ 6 (by decide))
    intro i lo hi
    rw [outside i (.inr (by omega)) (by omega), Table.building, log, call.ll]
    rfl
  intro i free away dest
  rw [outside i (by omega) (by omega), Table.building, Table.saved,
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem zstdFirstDefault (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 0) (space : FirstStorage domain w m)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w-128 ∨ w 2 ≤ dataAddress)
    (logOut : w 10+16 ≤ dataAddress ∨ dataAddress+rodata.length ≤ w 10+12)
    (tableOut : readLE m 8 (w 10)+256 ≤ dataAddress ∨
      dataAddress+rodata.length ≤ readLE m 8 (w 10)) :
    ∃ n v a table, Preserved t v ∧ v 10 = 1 ∧
      Link.AtPC text domain s (fuel+n) (ZstdPC.block+166) v a ∧ FirstDefault w m a table := by
  have := input.top
  have := input.fits 2
  have := space.room
  obtain ⟨pre,u,args,entry⟩ := zstdFirstBuilder hit input call mode space.frame space.bound rom
    (by omega) (fun i lo hi => space.stack i (by omega) (by omega)) (by omega)
  have := call.stack
  have := space.above
  have := space.dest
  have := call.table
  have depth : Table.defaultLog (t 13) = 6 := by rw [call.ll]; rfl
  have log : Table.logAddress t = w 10+12 := by rw [Table.logAddress,call.state,call.ll]
  obtain ⟨frame,data⟩ := args.defaultFrame pre (by omega) (by omega)
    (fun i lo hi => space.stack i (by omega) (by omega)) (by omega)
    (by rw [depth]; exact fun i lo hi => space.table i (by omega) (by omega))
    (by rw [depth]; omega) (by omega) (by omega) (by rw [depth]; omega)
  obtain ⟨k,r,a,table,same,back,outside,built,size,entries,len⟩ :=
    frame.run data args.link entry
  rw [depth] at outside size len
  rw [Zstd.buildFse_eq,depth,call.ll] at built
  obtain ⟨saved,stored,keep⟩ := call.defaultWrites input space args outside
  have spills (i : Nat) (lo : sp w+744 ≤ i) (hi : i < w 2) : a i = tableRAM w m i := by
    have := space.frame
    exact keep i (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
  obtain ⟨v,preserved,status,done⟩ :=
    zstdAfterFirstBuilder input link call pre args same saved spills back
  refine ⟨26+k+6,v,a,table,preserved,status,?_,
    ⟨built,size,⟨by rw [size]; exact len,?_⟩,stored.trans size.symm,keep⟩⟩
  · rw [← Nat.add_assoc, ← Nat.add_assoc]; exact done
  intro i e read
  rw [← call.table,← args.table]
  exact entries i e read

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
