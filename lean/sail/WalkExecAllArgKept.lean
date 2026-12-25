import WalkExecAllArgBankEntry
import WalkExecAllCallReady

/-! The receipt and argument stores do not touch the caller's live
  control frames or the machine fields used by subsequent opcodes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open ReleaseBatch Verifier BatchId CSource.Charge Native.Execute

variable {e : Main} {a z m out callerRAM : RAM} {s : Cpu} {w t : Registers}
  {bs rest : Bytes} {b id : UInt8} {st final : State} {args : List Arg}
  {effects : ReleaseBatch.Effects State} {k : Scope} {cur dest : Suspended}
  {frames : List Saved} {ids : List Nat} {work next : Work} {calls : UInt32}
  {lengths storage slots p len index pos cursor : Nat}

structure ArgKept (e : Main) (a m : RAM) : Prop where
  machine : ∀ i, e.v 10 ≤ i → i < e.v 10+360 → (i < e.v 10+16 ∨ e.v 10+28 ≤ i) → a i = m i
  frames : ∀ i, e.v 2+10112 ≤ i → i < e.v 2+10560 → a i = m i
  table : TableIntact e.v a m
  caller : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) m a

theorem ArgKept.trans (later : ArgKept e z a) (prior : ArgKept e a m) : ArgKept e z m :=
  ⟨fun i lo hi fee => (later.machine i lo hi fee).trans (prior.machine i lo hi fee),
    fun i lo hi => (later.frames i lo hi).trans (prior.frames i lo hi), later.table.trans prior.table,
    fun i live away => (later.caller i live away).trans (prior.caller i live away)⟩

theorem ArgKept.header (entry : DequeCaller e.domain e.v e.caller e.pc)
    (before : BeforeArgs e.v m a) (b id : UInt8) (work : Work) (calls : UInt32) :
    ArgKept e (recordRAM e b id m work calls) a := by
  have := entry.top
  have := entry.machine
  have := entry.high
  have same := recordRAM.keep (e := e) before b id work calls
  refine ⟨fun i lo hi fee => same i (by omega) (by omega) (by omega) fee,
    fun i lo hi => same i (by omega) (by omega) (by omega) (by omega),
    fun i area => same i (by omega) (by omega) (by omega) (by omega), ?_⟩
  intro i live _
  have := live.stack
  have := live.machine
  exact same i (by omega) (by omega) (by omega) (by omega)

theorem ArgKept.written (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : ArgSpace e.domain e.v e.workspace e.width p len)
    (visit : Writer e.v w) (writes : ArgWrites e.v w e.workspace e.width a m) : ArgKept e a m := by
  have := visit.low
  have := visit.stack
  refine ⟨fun i lo hi fee => writes.machineByte visit entry space i lo hi (by omega),
    fun i lo hi => writes.localByte visit entry space.toRegisterSpace i
      (by omega) (by omega) (by omega) (by omega) (by omega),
    fun i area => writes.localByte visit entry space.toRegisterSpace i
      (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  intro i live _
  have := live.stack
  have := live.machine
  have := live.tables
  exact writes i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) live.payload

theorem ArgKept.hashes (kept : ArgKept e a m) :
    ∀ i, e.v 10+28 ≤ i → i < e.v 10+36 → a i = m i :=
  fun i lo hi => kept.machine i (by omega) (by omega) (by omega)

theorem ArgKept.ready (kept : ArgKept e a m)
    (live : LiveFrames e.v m cur frames ids) (idle : Inactive e.v m ids)
    (remaining : LiveStream e cursor st.stream) (stream : StreamCounters e.v m e.length cursor)
    (caller : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m)
    (metadata : Metadata e m st.curve st.cache)
    (bound : st.remaining ≤ e.budget.remaining.toNat) (clean : st.code = [])
    (depth : dest.depth = cur.depth) (less : final.remaining ≤ st.remaining)
    (suffix : final.stream = st.stream) (curve : final.curve = st.curve)
    (cache : final.cache = st.cache) (code : final.code = st.code)
    (words : ResultWords e.v e.initial e.budget final a)
    (regs : CallRegisters e.v a e.workspace e.width final.registers)
    (banks : ArgBanks e lengths storage final a) (saved : ArgSaved e a callerRAM) :
    CallReady e lengths storage cursor callerRAM dest frames ids final a := by
  have active : readLE a 1 (e.v 10+73) = readLE m 1 (e.v 10+73) :=
    read_same _ _ fun i lo hi => kept.machine i (by omega) (by omega) (by omega)
  refine ⟨regs,banks,saved,⟨depth.trans live.level, live.stack.keep live.small live.limited ?_,
    (read_same _ _ ?_).trans live.definition, live.count, live.limited, live.branches,
    fun ne => active.trans (live.active ne)⟩, fun empty => active.trans (idle empty),
    suffix ▸ remaining, stream.keep (fun i lo hi => kept.machine i (by omega) (by omega) (by omega)),
    fun i region away => (kept.caller i region away).trans (caller i region away),
    ?_, words, Nat.le_trans less bound, code.trans clean⟩
  · intro i region
    change (e.v 2+10088+24 ≤ i ∧ i < e.v 2+10088+472) ∨ i = e.v 10+72 at region
    rcases region with range | eq
    · exact kept.frames i range.1 range.2
    exact kept.machine i (by omega) (by omega) (by omega)
  · exact fun i lo hi => kept.frames i (by omega) (by omega)
  rw [curve,cache]
  refine metadata.keep ?_ kept.table (metadata.active.keep ?_ kept.caller) (metadata.cache.keep ?_)
  all_goals intros i <;> intros <;> exact kept.machine i (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
