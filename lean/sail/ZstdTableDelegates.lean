import ZstdTableDefault
import ZstdSequenceRun

/-! Instantiate the two FSE transfers at the first sequence_table call.
  The builder has a separate return through sequence_table. The reader
  inherits the block's return address directly. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {w t u r : Registers} {m a : RAM}
  {fuel pc : Nat}

theorem tableRAM.rodata (h : Input domain w) (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w ∨ w 2 ≤ dataAddress) :
    Link.Rodata domain dataAddress rodata (tableRAM w m) := by
  refine ⟨rom.mapped, ?_⟩
  intro i hi
  exact ((tableRAM.scratch w m).outside h.space _ (by omega)).trans (rom.bytes i hi)

theorem zstdFirstReader (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 2) (bound : w 10+12 < 2^64)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w ∨ w 2 ≤ dataAddress) :
    ∃ u, Table.ReaderCall t u ∧ u 1 = address (ZstdPC.block+165) ∧
      Link.AtPC text domain s (fuel+20) ZstdPC.readFse u (tableRAM w m) := by
  obtain ⟨u, args, step⟩ := Table.zstdReadFse hit (call.mode.trans mode) (by rw [call.ll]; decide)
    (tableRAM.rodata input rom away) (by rw [Table.logAddress, call.state, call.ll]; exact bound)
  exact ⟨u, args, (args.kept 1 rfl).trans call.link, step⟩

theorem zstdFirstBuilder (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 0) (above : w 2 ≤ w 10) (bound : w 10+16 ≤ 2^64)
    (rom : Link.Rodata domain dataAddress rodata m)
    (room : 16 ≤ sp w) (stack : Mapped domain 16 (sp w-16))
    (away : dataAddress+rodata.length ≤ sp w-16 ∨ w 2 ≤ dataAddress) :
    Table.Predefined domain t (tableRAM w m) ∧
    ∃ u, Table.BuilderCall t u ∧ Link.AtPC text domain s (fuel+26) ZstdPC.buildFse u
      (Table.building t (tableRAM w m)) := by
  have span : 0x1100 ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1b658 := rfl
  have := input.top
  have h : Table.Predefined domain t (tableRAM w m) := by
    refine ⟨by rw [call.ll]; decide, call.mode.trans mode, by rw [call.stack]; exact room, ?_,
      tableRAM.rodata input rom (by omega), ?_, ?_, ?_⟩
    · rw [Table.sp, call.stack]; exact stack
    · rw [Table.sp, call.stack]; omega
    · rw [Table.logAddress, call.state, call.ll]; exact bound
    rw [Table.logAddress, call.state, call.ll, call.stack]
    have := input.top
    omega
  exact ⟨h, Table.zstdBuildFse hit h⟩

theorem zstdAfterFirstBuilder (input : Input domain w) (link : w 1 = address pc)
    (call : FirstTable w m t ZstdPC.block) (h : Table.Predefined domain t (tableRAM w m))
    (args : Table.BuilderCall t u) (same : Preserved u r)
    (keep : ∀ i, Table.sp t+8 ≤ i → i < t 2 → a i = Table.building t (tableRAM w m) i)
    (saved : ∀ i, sp w+744 ≤ i → i < w 2 → a i = tableRAM w m i)
    (hit : Link.AtPC text domain s fuel (ZstdPC.table+26) r a) :
    ∃ v, Preserved t v ∧ v 10 = 1 ∧ Link.AtPC text domain s (fuel+6) (ZstdPC.block+166) v a := by
  have := input.top
  have := input.fits 2
  obtain ⟨v, intact, result, returned⟩ := Table.zstdAfterBuildFse h call.link args same keep
    (by rw [call.stack]; omega) (by decide) hit
  have next := zstdBlockAfterFirstTable input link call intact saved returned
  rw [if_neg (by omega)] at next
  exact ⟨v, intact, result, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
