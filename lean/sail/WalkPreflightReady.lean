import WalkPreflightData
import WalkPreflightStep

/-! Reconstruct every call premise from the loop invariant. The
  entry register file changes, but the three pointers do not. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}

theorem Args.symm (args : Args v w) : Args w v :=
  ⟨args.sp.symm, args.machine.symm, args.state.symm⟩

theorem Args.frames (args : Args v w) {fs : List Saved} (fields : Scanning v a fs) :
    Scanning w a fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    obtain ⟨range, count, lower⟩ := fields
    exact ⟨⟨by rw [args.state]; exact range.size, by rw [args.state]; exact range.resume⟩,
      by rw [args.state]; exact count, ih lower⟩

theorem Args.rebase (args : Args v w) (state : ScanState v a st) : ScanState w a st :=
  ⟨by rw [args.state]; exact state.cursor, by rw [args.state]; exact state.limit,
    by rw [args.state]; exact state.depth, by rw [args.state]; exact state.loops,
    args.frames state.frames⟩

theorem Code.ready (code : Code text bytes addr start)
    (mem : Memory domain v p addr bytes wire m) (data : Directory domain v m d p dir current)
    (args : Args v w) (same : ScanChanges v a m) (state : ScanState v a st)
    (ok : Valid wire.length st) (entry : Ready s w (ptr start)) (ram : Covers s a domain)
    (fits : ∀ i, w i < 2^64) (back : w 1 = address pc) (scan : w 11 = 1) :
    Reply text domain s w pc a wire ((grammar Extensions.reader dir current).step wire st) := by
  obtain ⟨pos, len, fs⟩ := st
  have bounds : pos ≤ len ∧ len ≤ wire.length := ok.window
  have h := mem.caller args fits back bounds.2
  have reader := args.rebase state
  have stack : Stack domain w :=
    ⟨by rw [args.state]; exact mem.state.room, by rw [args.state]; exact mem.state.mapped,
      by rw [args.state, base, args.sp]; exact mem.state.apart⟩
  have ordinals : Ordinals w :=
    ⟨by rw [args.machine]; exact mem.ordinals.room,
      by rw [args.machine, base, args.sp]; exact mem.ordinals.stack,
      by rw [args.machine, args.state]; exact mem.ordinals.state⟩
  exact code.step entry ram h (mem.input args same reader ok) scan
    (mem.constants args same) (data.bindings args same) reader ok
    (by rw [args.state, args.sp]; exact mem.apart) stack (Nat.lt_of_le_of_lt bounds.2 mem.bound)
    mem.nonnull ordinals (by rw [args.machine]; exact mem.ordinal)
    (fun _ _ _ _ => data.call mem same args h)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
