import WalkPreflightSource
import WalkPreflightRun

/-! The two inlined preflight loops initialize the same six fields.
  The remaining frame slots are arbitrary at depth zero. -/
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
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}

def initReader (v : Registers) (m : RAM) (p n flag : Nat) : RAM :=
  let a := storeLE (storeLE m 4 (v 12+460) 0) 4 (v 12+464) 0
  let a := storeLE a 1 (v 12+468) flag
  let a := storeLE a 8 (v 12) p
  storeLE (storeLE a 8 (v 12+8) n) 8 (v 12+16) 0

def initTrace (op : Alu) (base p n flag : Nat) (tail : Trace) : Trace :=
  .write 4 (op.plus base 1292) (op.low 0) <|
  .write 4 (op.plus base 1296) (op.low 0) <|
  .write 1 (op.plus base 1300) (op.byte flag) <|
  .write 8 (op.plus base 832) p <|
  .write 8 (op.plus base 840) n <|
  .write 8 (op.plus base 848) 0 tail

variable {n flag base : Nat}

theorem initTrace.stores {tail : Trace} {exit : Link.Exit}
    (stack : Stack domain v) (reader : base+832 = v 12) (small : flag < 256)
    (done : Link.Reaches domain tail (initReader v m p n flag) exit) :
    Link.Reaches domain (initTrace rv base p n flag tail) m exit := by
  have := stack.room
  have field (offset : Nat) (bound : offset ≤ 468) :
      rv.plus base (832+offset) = v 12+offset := by
    have fits : base+(832+offset) < 2^64 := by omega
    exact (Nat.mod_eq_of_lt fits).trans (by omega)
  rw [initTrace, field 460 (by decide), field 464 (by decide), field 468 (by decide),
    field 0 (by decide), field 8 (by decide), field 16 (by decide)]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store
    (show rv.byte flag = flag from Nat.mod_eq_of_lt small) ?_))
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl done))

theorem initReader.scratch : Scratch v (initReader v m p n flag) m := by
  intro i _ outside
  unfold initReader
  iterate 6 rw [store_outside _ _ _ _ _ (by omega)]

theorem initReader.state (bound : wire.length < 2^32) :
    ScanState v (initReader v m p wire.length flag) (initial wire) := by
  unfold initReader
  refine ⟨read_store _ _ _ _ (by decide), ?_, ?_, ?_, trivial⟩
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (show wire.length < 2^64 by omega)
  · iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ (by decide)

theorem initReader.input (src : Source domain v p addr bytes wire m) (fits : p < 2^64) :
    Memory domain v p addr bytes wire (initReader v m p wire.length flag) := by
  refine ⟨src.retain initReader.scratch, ?_⟩
  unfold initReader
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  exact read_store _ _ _ _ fits

theorem initReader.directory (data : Contents domain v m d p dir current)
    (small : flag < 256) (mode : flag = 0 ↔ current = none) :
    Directory domain v (initReader v m p n flag) d p dir current := by
  refine ⟨data.retain initReader.scratch, ?_⟩
  unfold initReader
  iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
  rw [read_store _ _ _ _ small]
  exact mode

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
