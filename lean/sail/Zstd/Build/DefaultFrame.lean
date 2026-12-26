import Zstd.Build.DefaultData
import ZstdTableDefault

/-! The linked sequence_table prologue stores the log and its return
    link before calling build_fse. The corresponding default frequencies
    must remain readable across those writes and the builder's frame. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {domain : Nat → Prop} {t u : Registers} {m : RAM}

private theorem Predefined.buildingRom (pre : Predefined domain t m)
    (away : dataAddress+rodata.length ≤ t 2-128 ∨ t 2 ≤ dataAddress)
    (logOut : logAddress t+4 ≤ dataAddress ∨ dataAddress+rodata.length ≤ logAddress t) :
    Link.Rodata domain dataAddress rodata (building t m) := by
  have := pre.room
  refine ⟨pre.rom.mapped, ?_⟩
  intro i hi
  rw [building, saved, store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by unfold sp; omega)]
  exact pre.rom.bytes i hi

theorem BuilderCall.defaultFrame (args : BuilderCall t u) (pre : Predefined domain t m)
    (top : t 2 < 2^64) (room : 128 ≤ t 2) (stack : Mapped domain 112 (t 2-128))
    (above : t 2 ≤ t 12)
    (table : Mapped domain (4 * 2^defaultLog (t 13)) (t 12))
    (dest : t 12 + 4 * 2^defaultLog (t 13) + 3 < 2^64)
    (away : dataAddress+rodata.length ≤ t 2-128 ∨ t 2 ≤ dataAddress)
    (logOut : logAddress t+4 ≤ dataAddress ∨ dataAddress+rodata.length ≤ logAddress t)
    (tableOut : t 12 + 4 * 2^defaultLog (t 13) ≤ dataAddress ∨
      dataAddress+rodata.length ≤ t 12) :
    Build.Frame domain u (defaultLog (t 13)) (defaultFreq (t 13)) ∧
    Build.Frequencies u (building t m) (defaultFreq (t 13)) := by
  have rom := pre.buildingRom away logOut
  have len := defaultLength pre.index
  have ptr := args.data
  have base : u 2 = t 2-16 := args.stack
  have frame : Build.sp u = t 2-128 := by unfold Build.sp; omega
  have out := args.table
  obtain ⟨lo,hi,limit⟩ := defaultRange pre.index
  refine ⟨⟨defaultValid pre.index, args.log, args.count.trans len.symm, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, .inr (by omega), ?_, ?_⟩, defaultFrequencies rom pre.index ptr⟩
  · rw [frame]; exact stack
  · rw [out]; exact table
  · rw [out]; exact dest
  · rw [ptr]; exact defaultMapped rom pre.index
  · rw [ptr,len]; omega
  · rw [ptr,len,frame]; omega
  · rw [ptr,len,out]; omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
