import WalkExecMeter

/-! Keep the linked jump table across clearing lengths, allocating
  storage and initializing the execution reader. Reads use the
  actual execution stack offsets and the release constant image. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

structure ExecConstants (domain : Nat → Prop) (v : Registers) (m : RAM) (addr : Nat)
    (image : List Nat) : Prop extends Link.Rodata domain addr image m where
  coverage : addr ≤ 0x1b078 ∧ 0x1b29c ≤ addr + image.length
  outside : OutsideDeque v addr image.length

theorem ExecConstants.keep (rom : ExecConstants domain v m addr bytes)
    (same : ∀ k, addr ≤ k → k < addr+bytes.length → a k = m k) :
    ExecConstants domain v a addr bytes :=
  ⟨⟨rom.mapped, fun i lo => (same _ (by omega) (by omega)).trans (rom.bytes i lo)⟩,
    rom.coverage, rom.outside⟩

theorem RuntimeDirectory.constantsAt
    (data : RuntimeDirectory domain v m program origin addr bytes dir)
    (safe : OutsideDeque v addr bytes.length) :
    ExecConstants domain v m addr bytes :=
  ⟨data.source.rom.toRodata, data.source.rom.covers, safe⟩

theorem ExecConstants.clear (rom : ExecConstants domain v m addr bytes)
    (space : ArenaSpace domain v workspace slots width)
    (safe : AwayFromWorkspace workspace slots width addr bytes.length) :
    ExecConstants domain v (clearLengths m workspace) addr bytes := by
  have := space.headerSize
  unfold AwayFromWorkspace at safe
  exact rom.keep (fun k lo hi => if_neg (by omega))

theorem ExecConstants.allocate {zero : Bool} {contents : RAM}
    (rom : ExecConstants domain v m addr bytes)
    (fresh : addr+bytes.length ≤ storage ∨ storage+size ≤ addr) :
    ExecConstants domain v (allocationRAM m zero storage size contents) addr bytes :=
  rom.keep (fun k lo hi => allocationRAM.outside (by omega))

theorem ExecConstants.first (rom : ExecConstants domain v m addr bytes)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255)
    (safe : AwayFromWorkspace workspace slots width addr bytes.length) :
    ExecConstants domain v (firstRAM v m workspace count storage p n) addr bytes := by
  have := space.headerSize
  have := rom.outside.1
  unfold AwayFromWorkspace at safe
  apply rom.keep
  intro k lo hi
  rw [firstRAM, execRAM.keep (by omega) (by omega), storageRAM.keep (by omega) (by omega) (by omega)]

theorem ExecConstants.separation (rom : ExecConstants domain v m addr bytes)
    (args : TableArgs domain v w) (call : ExecCall v w site owner)
    (entry : DequeCaller domain v caller pc) : Protected w ∧ SeparateMeter w := by
  obtain ⟨low, high⟩ := rom.coverage
  obtain ⟨stack, machine⟩ := rom.outside
  have := entry.top
  have := entry.high
  have := entry.machine
  have := args.sp
  have := call.reader
  have := call.machine
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
