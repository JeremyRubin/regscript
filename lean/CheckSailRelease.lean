import RegScript.CSourceReleaseBody
import RegScript.CSource.Public.Active
import RegScript.Nano.Values.SpecialString
import RegScript.Nano.Values.SliceSource
import WalkExecAllConstantModel
import WalkExecAllPairModel
import WalkExecAllTimelockModel
import WalkExecAllByteModel
import WalkExecAllArithModel
import WalkExecAllProductModel
import WalkExecAllPackModelStore
import WalkExecAllSliceEffects
import InputDelivery
import InputServiceTable
import InputServiceInput
import WalkExecAllExtensionBody
import WalkExecAllShaRelease
import WalkExecAllTapBody
import InputWitnessRun
import InputCallback
import InputStandaloneSelect
import InputReserveLinked
import InputPrefixReject
import InputPrefixMemoryLayout
import InputReceiptBytes
import WalkExecAllServiceRelease
import WalkExecEarlyResult
import WalkExecProgramBytes
import WalkExecSpent
import VerifierFirstCall
import VerifierMetered
import VerifierMarkerDispatch
import WalkExecArgCost
import WalkExecArgReject
import WalkExecTarget
import WalkExecCalleeReplay

/-! Instantiate the standalone Sail proofs with the same services and
  main result as the Lake release build. The input condition includes
  every early exit and all complete scans that can stop before dispatch. -/
namespace RegScript.RV64.SailProof

open Verifier WalkBatch.Preflight

noncomputable section

private theorem restrictFresh {domain safe fresh : Nat → Prop} {v caller : Registers}
    {s : Cpu} {m : RAM} {workspace pc slots width : Nat} {dir : ReleaseControl.Directory} {ok : Bool}
    (run : FinishedPaths text domain s v caller pc m routineScanSite workspace slots width dir safe ok)
    (narrow : ∀ p, fresh p → safe p) :
    FinishedPaths text domain s v caller pc m routineScanSite workspace slots width dir fresh ok := by
  unfold FinishedPaths at *
  cases plan : backing dir slots width with
  | resident => rw [plan] at run; exact run
  | allocate zero =>
    rw [plan] at run
    obtain ⟨_, _, hit, call, resume⟩ := run
    refine ⟨_, _, hit, call, ?_⟩
    intro p contents fits clear back t ready ram same value
    have next := resume p contents fits clear back t ready ram same value
    dsimp only at next
    split
    · rename_i null
      rw [if_pos null] at next
      exact next
    rename_i live
    rw [if_neg live] at next
    exact fun h => next (narrow p h)

private theorem noWork (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (state : ReleaseMachine.State)
    (zero : state.remaining = 0) :
    (Extensions.services ctx host).debit 1 state = none := by
  change Option.map Prod.snd (ReleaseMachine.debit 1 state) = none
  simp [ReleaseMachine.debit, zero]

theorem deque_run {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (separate : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (counters : StreamCounters (dequeView caller) m length pos) (remaining : length = pos + stream.length)
    (closed : ∀ dir, preflightDecision program work = .inr dir →
      dir.main = [] ∨ ReleaseDirectory.parse program = some (dir, work.remaining.toNat)) :
    let v := dequeView caller
    let accepted := (Extensions.run ctx host program stream work.remaining.toNat).isSome
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        match preflightDecision program work with
        | .inl _ => CallerResult text domain back caller pc a accepted
        | .inr dir => FinishedPaths text domain back v caller pc a routineScanSite workspace
            slots width dir (fun p => FreshProgram v p (storageBytes dir) (caller 11) program.length)
            accepted) s := by
  apply (deque_main entry ram input space data).map
  intro back run
  cases decision : preflightDecision program work with
  | inl ok =>
    have out := run.compare exec_finish input space (by simp [decision]) counters remaining
      (Extensions.services ctx) host
    unfold ClosedResult at out
    rw [decision] at out
    exact out
  | inr d =>
    by_cases empty : d.main = []
    · have out := run.compare exec_finish input space (by simp [decision, empty]) counters remaining
        (Extensions.services ctx) host
      unfold ClosedResult at out
      rw [decision] at out
      obtain ⟨_, writes, result⟩ := out
      exact ⟨_, writes, restrictFresh result (fun _ h => h.1)⟩
    exact run.noWork exec_finish walk_debit input space separate decision empty
      ((closed d decision).resolve_left empty) (Extensions.services ctx) (noWork ctx) host stream

/- Use the actual release services for every literal debit and write.
    The invoked routine is downstream of this result. -/
open ReleaseBatch in
theorem release_literals {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m : RAM}
    {pc backPC fuel workspace width p len : Nat} {id arity : UInt8}
    {work : CSource.Charge.Work} {calls : UInt32} {bs rest banks : Bytes}
    {values : List Bytes} {st : ReleaseMachine.State}
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (args : Batch.Arguments text domain s batchId w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (invoke : ReleaseControl.Invoke ReleaseMachine.State)
    (ords : List Nat) (ifs : Nat) :
    let effects := ReleaseControl.callEffects (Extensions.services ctx host) invoke ords ifs
    Link.ThroughMoves text domain
      (ArgPost text domain batchId v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s :=
  batch_literals visit entry space state args read
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ positive limit capacity

/-- The services used when the release interpreter starts main. -/
def mainEffects (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (program : List UInt8) (dir : ReleaseControl.Directory)
    (defs : List ReleaseControl.Routine) : ReleaseBatch.Effects ReleaseMachine.State :=
  let e := (Extensions.services ctx {host with program}).located dir
  ReleaseControl.callEffects e (ReleaseControl.invoke e defs) [] 0

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_first_literals {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width first cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs wire rest stream : Bytes} {values : List Bytes}
    {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+72) = caller 11)
    (ready : ReleaseControl.definitionsUsing Extensions.reader dir =
      some (ReleaseControl.Definitions.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        Recorded (dequeView caller) 0 a defs ∧
        FirstCallPaths text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width batchId program dir dataAddress rodata work cost calls defn.peak
          b id bs first wire.length rest stream values (mainEffects ctx host program dir defs)) s :=
  deque_first_literals entry ram input space header apart sep decision parsed initial base ready
    head kind funded inputs body summary read ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ capacity

private theorem releaseDispatch (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    UnitDispatch ((Extensions.services ctx host).located dir) := by
  intro st
  change ((ReleaseMachine.debit 1 st).map Prod.snd).map
    (fun s => {s with dispatched := s.dispatched+1}) = _
  unfold ReleaseMachine.debit
  split <;> split <;> first | rfl | omega

/- A funded header with no work left to execute the callee.
    The threshold includes the additional BATCH record charge. -/
open ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_short_call {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs rest stream : Bytes} {values : List Bytes}
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (sep : WriteSeparation domain (dequeView caller) workspace width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+72) = caller 11)
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width)
    (short : work.remaining.toNat ≤ firstCost cost b values) :
    Extensions.run ctx host program stream work.remaining.toNat = none ∧
      Link.ThroughFills text domain (fun back =>
        ∃ a, ReturnedCall text domain back (dequeView caller) caller pc a routineScanSite
          workspace slots width program dir dataAddress rodata false) s := by
  obtain ⟨defs, first, wire, defn, ready, body, summary, compiled⟩ :=
    preflightDecision.target decision parsed inputs
  have effects : LiteralEffects (mainEffects ctx host program dir defs) :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have exhausted := (effects.firstBalance (stream := stream) parsed inputs read funded).exhausted short
  have positiveBody := routine_nonempty parsed body
  have dispatch := releaseDispatch ctx {host with program} dir
  have failed := dispatch.reject (id := id) summary compiled positiveBody exhausted
  refine ⟨preflightDecision.rejectRecord decision parsed ready head kind funded inputs read
    (Extensions.services ctx) host dispatch failed, ?_⟩
  have run := release_first_literals (stream := stream) ctx host entry ram input space header apart sep
    decision parsed initial base ready head kind funded inputs body summary read capacity
  exact run.map fun _ ⟨a, _, _, paths⟩ =>
    ⟨a, paths.reject funded exec_finish walk_debit input.toDequeCaller positiveBody exhausted⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
theorem specialBytes.release {id : UInt8} (valid : id.toNat ≤ ReleaseConstantFields.lastID) :
    ReleaseMachine.specialStrings[id.toNat]? = some (specialBytes rodata id) := by
  have checked : ∀ i : Fin 7,
      ReleaseMachine.specialStrings[i.val]? = some (specialBytes rodata i.val.toUInt8) := by
    decide +kernel
  simpa using checked ⟨id.toNat, Nat.lt_succ_of_le valid⟩

open NanoBase WalkBatch.Preflight.Replay in
private theorem releasePricedWrite (st : ReleaseMachine.State) (b : UInt8) (xs : Bytes)
    (cost : Nat) (fits : xs.length ≤ 520) (clean : st.code = []) :
    ((WalkMeter.chargeState {st with code := []} cost 0).bind fun paid =>
      (ReleaseMachine.write (b.toNat % 16) xs paid).map Prod.snd) = pricedWrite st b xs cost := by
  simp only [WalkMeter.chargeState, WalkMeter.paid, pricedWrite, fits, ↓reduceIte, Nat.add_zero]
  split
  · let paid := {st with remaining := st.remaining-cost}
    have write := writeValue.store paid b xs fits
    simp only [bind, guard, pure, failure, WalkPayload.frameResult, List.isEmpty_nil, ↓reduceIte] at write
    have code : {paid with code := []} = paid := by unfold paid; rw [← clean]
    simp only [Option.bind_some, Option.map_eq_bind]
    exact write.trans (congrArg (fun t => writeValue t b xs) code)
  rfl

/-- Only the operation and its local reader are expanded. The location
    is still the byte position in the original signed program. -/
private theorem releasePacked {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
    {dir : ReleaseControl.Directory} {b h : UInt8} {args fields : Bytes}
    (plain : Extensions.opcode b args = none)
    (packed : Extensions.Packing.operands b args = some (h,fields)) (ords : List Nat) (pos : Nat) :
    ((Extensions.services ctx host).located dir).ordinary ords pos b args =
      ReleaseMachine.ordinary host ords (dir.starts.1+pos) h fields := by
  simp [ReleaseControl.Effects.located, Extensions.services, plain, packed]

private theorem releaseOrdinary {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
    {dir : ReleaseControl.Directory} {b : UInt8} {args : Bytes}
    (plain : Extensions.opcode b args = none ∧ Extensions.Packing.operands b args = some (b,args))
    (ords : List Nat) (pos : Nat) :
    ((Extensions.services ctx host).located dir).ordinary ords pos b args =
      ReleaseMachine.ordinary host ords (dir.starts.1+pos) b args :=
  releasePacked plain.1 plain.2 ords pos

private theorem basePlain {b : UInt8} {args : Bytes}
    (family : b.toNat / 16 ∈ [0,2,3,4,7,9,10,12]) (assigned : b ≠ 0xcf) :
    Extensions.opcode b args = none := by
  have facts : Extensions.opcode b [] = none ∧ b.toNat / 16 ≠ 11 ∧ b.toNat / 16 ≠ 13 :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      x.toNat / 16 ∈ [0,2,3,4,7,9,10,12] → x ≠ 0xcf →
        Extensions.opcode x [] = none ∧ x.toNat / 16 ≠ 11 ∧ x.toNat / 16 ≠ 13 by
        decide +kernel) b.toFin family assigned
  obtain ⟨empty,h,k⟩ := facts
  simpa [Extensions.opcode,h,k] using empty

private theorem baseOpcode {b : UInt8} {args : Bytes}
    (family : b.toNat / 16 ∈ [0,2,12]) (assigned : b ≠ 0xcf) :
    Extensions.opcode b args = none ∧ Extensions.Packing.operands b args = some (b,args) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at family
  have short : b ≠ 0x54 := by rintro rfl; revert family; decide
  rcases family with h|h|h <;>
    exact ⟨basePlain (by rw [h]; decide) assigned,
      by simp [Extensions.Packing.operands, short, h, Extensions.Alu.operands]⟩

private theorem policyPlain {b kind : UInt8} {args : Bytes}
    (family : b.toNat / 16 = 11) (plain : kind ≠ 0x32) :
    Extensions.opcode b (kind::args) = none := by
  have empty : Extensions.opcode b [] = none :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      h.toNat / 16 = 11 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  simpa [Extensions.opcode, family, plain] using empty

private theorem policyOpcode {b kind : UInt8} {args : Bytes}
    (family : b.toNat / 16 = 11) (normal : kind ≠ 0x24 ∧ kind ≠ 0x32) :
    Extensions.opcode b (kind::args) = none ∧
      Extensions.Packing.operands b (kind::args) = some (b,kind::args) := by
  have short : b ≠ 0x54 := by rintro rfl; contradiction
  constructor
  · exact policyPlain family normal.2
  simp [Extensions.Packing.operands, short, family, normal.1]

private theorem specialOpcode {b tag : UInt8} (family : b.toNat / 16 = 13)
    (valid : 48 ≤ tag.toNat ∧ tag.toNat ≤ 54) :
    Extensions.opcode b [tag] = none ∧
    Extensions.Packing.operands b [tag] = some (0x20+b%16, [255,tag%16]) ∧
    (0x20+b%16).toNat/16 = 2 ∧ (0x20+b%16).toNat%16 = b.toNat%16 ∧
    (tag%16).toNat ≤ ReleaseConstantFields.lastID := by
  let i : Fin 16 := ⟨b.toNat%16, by omega⟩
  let j : Fin 7 := ⟨tag.toNat-48, by omega⟩
  have hb : b = (208 + i.val).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [i] <;> omega
  have ht : tag = (48 + j.val).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [j] <;> omega
  rw [hb, ht]
  exact (show ∀ i : Fin 16, ∀ j : Fin 7, let h := (208 + i.val).toUInt8
    let t := (48 + j.val).toUInt8
    Extensions.opcode h [t] = none ∧
      Extensions.Packing.operands h [t] = some (0x20+h%16,[255,t%16]) ∧
      (0x20+h%16).toNat/16 = 2 ∧ (0x20+h%16).toNat%16 = h.toNat%16 ∧
      (t%16).toNat ≤ ReleaseConstantFields.lastID by decide +kernel) i j

open NanoBase WalkBatch.Preflight.Replay in
theorem releaseConstant (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ConstantEffects ((Extensions.services ctx host).located dir) rodata := by
  constructor
  · intro ords pos b args xs st family plain read clean
    rw [releaseOrdinary (b := b) (args := args)
      (baseOpcode (by rw [family]; decide) (by rintro rfl; contradiction))]
    rw [WalkPayload.constantSource host ords _ _ _ _ family plain]
    by_cases fits : xs.length ≤ 520
    · simp only [WalkPayload.literal, read, bind, Option.bind_some, ↓reduceIte, fits,
        and_self, guard, pure, List.take_length]
      simpa only [Option.map_eq_bind, Function.comp_def] using
        releasePricedWrite st b xs (VM.units xs.length) fits clean
    simp [WalkPayload.literal, read, fits, guard, failure, pricedWrite]
  · intro ords pos b tag st family valid clean
    obtain ⟨plain, packed, literal, dst, row⟩ := specialOpcode family valid
    rw [releasePacked plain packed,
      WalkPayload.specialSource host ords _ _ _ _ literal row _ (specialBytes.release row), dst]
    exact releasePricedWrite st b _ _ (by rw [specialBytes.length]; decide) clean

open WalkBatch.Preflight.Replay in
theorem releaseNot (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    NotEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b sel st family clean
  rw [releaseOrdinary (policyOpcode (kind := 10) family (by decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  exact notValue.store ords b sel st clean

open WalkBatch.Preflight.Replay in
theorem releaseSize (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    SizeEffects ((Extensions.services ctx host).located dir) host.program.length := by
  intro ords pos b sel st family clean
  rw [releaseOrdinary (policyOpcode (kind := 11) family (by decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  exact SizeEffects.store host.program.length ords b sel st clean

open WalkBatch.Preflight.Replay in
theorem releasePair (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    PairEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b kind l r st family pair clean
  rw [releaseOrdinary (policyOpcode (kind := kind) family (by rcases pair with rfl | rfl | rfl <;> decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  have store := PairEffects.store ords b kind l r st clean
  rcases pair with rfl | rfl | rfl <;> exact store

open WalkBatch.Preflight.Replay in
theorem releaseBytes (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ByteEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b kind l r st family clean bound
  rw [releaseOrdinary (b := b) (args := VM.CPolicyBytes.args kind l r)
    (by cases kind <;> exact policyOpcode family (by decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  have store := ByteEffects.store ords b kind l r st clean bound
  cases kind <;> exact store

open WalkBatch.Preflight.Replay in
theorem releaseArith (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ArithEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos b kind l r st family simple clean
  rw [releaseOrdinary (policyOpcode (kind := kind) family (by rcases simple with rfl | rfl | rfl | rfl <;> decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  have store := ArithEffects.store ords b kind l r st clean
  rcases simple with rfl | rfl | rfl | rfl <;> exact store

open WalkBatch.Preflight.Replay in
theorem releaseJoinBits (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    JoinBitsEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b l r shift st family clean
  have plain : Extensions.opcode b [l,r,shift] = none :=
    basePlain (by rw [family]; decide) (by rintro rfl; contradiction)
  have packed : Extensions.Packing.operands b [l,r,shift] =
      some (b,[l%128,r%128,shift%128,1+l/128+2*(r/128)+4*(shift/128)]) := by
    have other : b ≠ 0x54 := by rintro rfl; contradiction
    simp only [Extensions.Packing.operands, family, other, ↓reduceIte]
    rfl
  simp only [ReleaseControl.Effects.located, Extensions.services, plain, packed]
  change ReleaseMachine.ordinary host ords (dir.starts.1+pos) b
    [l%128,r%128,shift%128,1+l/128+2*(r/128)+4*(shift/128)] st = _
  have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
      ReleaseMachine.joinBits false ords.head? (b.toNat%16) := by
    have fam : (ReleaseMachine.family b).val = 4 := family
    simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire, ReleaseMachine.baseTarget]
  rw [ReleaseMachine.ordinary, op]
  exact JoinBitsEffects.store ords.head? b _ _ _ _ st clean

open WalkBatch.Preflight.Replay in
theorem releaseLoad (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    LoadEffects ((Extensions.services ctx host).located dir) := by
  constructor
  · intro ords pos b st family clean
    rw [releaseOrdinary (policyOpcode (kind := 42) family (by decide))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact LoadEffects.storeNarrow b st clean
  · intro ords pos b st family clean
    rw [releaseOrdinary (policyOpcode (kind := 43) family (by decide))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact LoadEffects.storeCompact b st clean

open WalkBatch.Preflight.Replay in
theorem releaseArg (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ArgEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b st family clean
  rw [releaseOrdinary (policyOpcode (kind := 1) family (by decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  exact ArgEffects.store b st clean

open WalkBatch.Preflight.Replay in
theorem releaseRead (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ReadEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b width st family clean
  rw [releaseOrdinary (baseOpcode (b := b) (by rw [family]; decide) (by rintro rfl; contradiction))]
  have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
      ReleaseMachine.baseTarget false host ords.head? (dir.starts.1+pos) (b.toNat%16) .read := by
    have fam : (ReleaseMachine.family b).val = 0 := family
    simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire]
  rw [ReleaseMachine.ordinary, op]
  exact ReadEffects.store b width st clean

open WalkBatch.Preflight.Replay in
theorem releasePack (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    PackEffects ((Extensions.services ctx host).located dir) := by
  constructor
  · intro ords pos b sel st family clean
    rw [releaseOrdinary (policyOpcode (kind := 44) family (by decide))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact PackEffects.storeCompact ords.head? b sel st clean
  · intro ords pos b sel format st family clean
    rw [releaseOrdinary (policyOpcode (kind := 45) family (by decide))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact PackEffects.storeUnpack ords.head? b sel format st clean
  · intro ords pos b sel format st family clean
    rw [releaseOrdinary (policyOpcode (kind := 46) family (by decide))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact PackEffects.storePack ords.head? b sel format st clean

open WalkBatch.Preflight.Replay in
theorem releaseReduction (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ReductionEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b x y extra l r flags ok st family form clean
  have plain : Extensions.opcode b (x::y::extra) = none :=
    basePlain (by rw [family]; decide) (by rintro rfl; contradiction)
  have packed : Extensions.Packing.operands b (x::y::extra) =
      if ok then some (b,[l,r,flags]) else none := by
    have other : b ≠ 0x54 := by rintro rfl; contradiction
    simp only [Extensions.Packing.operands, family, other, ↓reduceIte]
    cases form with
    | short => rfl
    | long flags tag =>
      change (do
         let fields ← (do
           guard (y ≥ 32 ∨ flags ≥ 8)
           pure [x,y,flags] : Option Bytes)
         pure (b,fields) : Option (UInt8 × Bytes)) = _
      by_cases valid : y ≥ 32 ∨ flags ≥ 8 <;> simp [valid, guard, failure]
  simp only [ReleaseControl.Effects.located, Extensions.services, plain, packed]
  cases ok with
  | false => rfl
  | true =>
    have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
        ReleaseMachine.reduceBytes false ords.head? (b.toNat%16) := by
      have fam : (ReleaseMachine.family b).val = 10 := family
      simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire, ReleaseMachine.baseTarget]
    change ReleaseMachine.ordinary host ords (dir.starts.1+pos) b [l,r,flags] st = _
    rw [ReleaseMachine.ordinary, op]
    exact ReductionEffects.store ords.head? b l r flags st clean

open WalkBatch.Preflight.Replay in
theorem releaseCurve (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    CurveEffects host.domain ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos width fields st clean
  change ReleaseMachine.ordinary host ords (dir.starts.1+pos) 0x55 (width::fields) st = _
  exact CurveEffects.store host.domain width fields st clean

open WalkBatch.Preflight.Replay in
theorem releaseSchnorr (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    SchnorrEffects host.schnorr ((Extensions.services ctx host).located dir) := by
  have run (ords : List Nat) (pos : Nat) (b l r q : UInt8) (st : ReleaseMachine.State)
      (family : b.toNat/16 = 11) (clean : st.code = []) :
      ReleaseMachine.ordinary host ords pos b [36,l,r,q] st =
        schnorrResult host.schnorr ords.head? b l r q st := by
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    exact SchnorrEffects.check host.schnorr ords.head? b l r q st clean
  constructor
  · intro ords pos b l r q st family clean
    have tag := policyPlain (args := [l,r,q]) (kind := 36) family (by decide)
    simp only [ReleaseControl.Effects.located, Extensions.services, tag,
      Extensions.Packing.operands_long_schnorr family]
    split
    · rfl
    exact run ords _ b l r q st family clean
  intro ords pos x y st clean
  have tag : Extensions.opcode 0x54 [x,y] = none := rfl
  simp only [ReleaseControl.Effects.located, Extensions.services, tag,
    Extensions.Packing.operands_schnorr]
  split
  · have family : (0xb0+x/16).toNat/16 = 11 :=
      (by decide +kernel : ∀ i : Fin 256, (0xb0+UInt8.ofFin i/16).toNat/16 = 11) x.toFin
    exact run ords _ _ _ _ _ st family clean
  rename_i bad
  exact (SchnorrEffects.invalidShort host.schnorr ords.head? x y st bad).symm

open WalkBatch.Preflight.Replay in
theorem releaseTimelock (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    TimelockEffects host.context ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b kind sel st assigned which clean
  rw [releaseOrdinary (b := b) (args := [sel]) (by
    unfold ReleaseEffectFields.kind at assigned
    split at assigned <;> first | exact ⟨rfl, rfl⟩ | contradiction)]
  have family : (ReleaseMachine.family b).val = 5 := by
    unfold ReleaseEffectFields.kind at assigned
    split at assigned <;> first | rfl | contradiction
  simp only [ReleaseMachine.ordinary, ReleaseMachine.execute, family, assigned,
    show (5 : Nat) ≠ 11 by decide, show (5 : Nat) ≠ 2 by decide, ↓reduceIte]
  rcases which with rfl | rfl | rfl | rfl <;>
    exact TimelockEffects.store host.context ords.head? _ sel st clean (by decide)

open WalkBatch.Preflight.Replay in
theorem releaseChain (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ChainEffects host.context ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b f tags st family number clean
  have select : Extensions.opcode b (f.wire ++ tags) = some .chain := by
    have empty : Extensions.opcode b [] = some .chain :=
      (show ∀ i : Fin 256, let x := UInt8.ofFin i
        x.toNat / 16 = 14 → Extensions.opcode x [] = some .chain by decide +kernel) b.toFin family
    simpa [Extensions.opcode, family] using empty
  simp only [ReleaseControl.Effects.located, Extensions.services, select, f.decode]
  by_cases valid : f.canonical
  case neg => simp only [if_neg valid]
  simp only [if_pos valid]
  refine ChainEffects.store host.context (CSource.ReleaseHashRounds.chain false host.context) ?_
    ords.head? b f.seed f.digit f.stop f.widths f.count tags st number clean
  intro parts width size first last state valid
  simp only [CSource.ReleaseHashRounds.chain, guard, if_pos valid, ↓reduceIte, Bool.false_eq_true,
    BaseMode.chain_eq, bind, pure, Option.bind_some]

set_option maxHeartbeats 8000000 in
private theorem sighashOpcode {b tag : UInt8} (family : b.toNat / 16 = 13)
    (low : tag.toNat ≤ 47) :
    Extensions.opcode b [tag] = none ∧
    Extensions.Packing.operands b [tag] =
      if tag = 4 ∨ tag = 12 ∨ tag = 31 ∨ tag = 47 then none
      else some (b,[BaseOp.Sighash.expanded tag]) := by
  let i : Fin 16 := ⟨b.toNat%16, by omega⟩
  let j : Fin 48 := ⟨tag.toNat, by omega⟩
  have hb : b = (208 + i.val).toUInt8 := by apply UInt8.toNat_inj.mp; simp [i]; omega
  have ht : tag = j.val.toUInt8 := by simp [j]
  rw [hb, ht]
  exact (show ∀ i : Fin 16, ∀ j : Fin 48, let h := (208 + i.val).toUInt8
    let t := j.val.toUInt8
    Extensions.opcode h [t] = none ∧ Extensions.Packing.operands h [t] =
      if t = 4 ∨ t = 12 ∨ t = 31 ∨ t = 47 then none
      else some (h,[BaseOp.Sighash.expanded t]) by decide +kernel) i j

open WalkBatch.Preflight.Replay in
theorem releaseSighash (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    SighashEffects host.context dir.starts.1 ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b operand st family low clean
  obtain ⟨plain,packed⟩ := sighashOpcode family low
  split at packed
  · rename_i invalid
    have bad : ∃ flag, VM.hashType {registers := st.registers} (BaseOp.Sighash.expanded operand) =
        some flag ∧ ¬(VM.CCrypto.sighashSlot flag).toNat < 7 := by
      rcases invalid with rfl | rfl | rfl | rfl
      · exact ⟨128,rfl,by decide⟩
      · exact ⟨128,rfl,by decide⟩
      · exact ⟨31,rfl,by decide⟩
      · exact ⟨31,rfl,by decide⟩
    obtain ⟨flag,eq,reject⟩ := bad
    simp [ReleaseControl.Effects.located, Extensions.services, plain, packed,
      sighashResult, eq, CSource.Sighash.cached, reject]
  rw [releasePacked plain packed]
  have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
      ReleaseMachine.sigHash false host ords.head? (dir.starts.1+pos) (b.toNat%16) := by
    have fam : (ReleaseMachine.family b).val = 13 := family
    simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire, ReleaseMachine.baseTarget]
  rw [ReleaseMachine.ordinary, op]
  exact SighashEffects.store host.context (dir.starts.1+pos) b (BaseOp.Sighash.expanded operand) st clean

open WalkBatch.Preflight.Replay in
theorem releasePath (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    PathEffects host.context ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b f st family clean
  have plain := basePlain (b := b) (args := f.wire) (by rw [family]; decide)
    (by rintro rfl; contradiction)
  have unpack := f.decode b family
  by_cases canonical : f.canonical
  case neg =>
    simp [ReleaseControl.Effects.located, Extensions.services, plain, unpack, canonical]
  rw [if_pos canonical]
  by_cases index : 128 ≤ f.tag → f.index < 15
  case neg =>
    have invalid : f.index = 15 := by
      have high : 128 ≤ f.tag := Classical.byContradiction fun bad =>
        index (fun h => False.elim (bad h))
      have fail : ¬f.pair / 16 < 15 := by
        intro ok
        exact index fun _ => by simpa [HashOp.PathFields.index, high] using ok
      rw [HashOp.PathFields.index, if_pos high]
      exact (show ∀ i : Fin 256, let p := UInt8.ofFin i
        ¬ p / 16 < 15 → p / 16 = 15 by decide +kernel) f.pair.toFin fail
    rw [if_neg (fun ok => index ok.2)] at unpack
    simp only [ReleaseControl.Effects.located, Extensions.services, plain, unpack,
      pathResult, invalid]
    cases SourceOp.value st.registers st.banks ords.head? f.pre <;> rfl
  rw [if_pos ⟨canonical,index⟩] at unpack
  rw [releasePacked plain unpack]
  have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
      ReleaseMachine.path false Compute.path host ords.head? (b.toNat%16) := by
    have fam : (ReleaseMachine.family b).val = 7 := family
    simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire]
    rfl
  rw [ReleaseMachine.ordinary, op]
  refine PathEffects.store host.context (CSource.ReleaseHashRounds.path false host.context) ?_
    ords.head? b f.pre f.index f.mode f.widths f.node st clean
  intro pre width size index depth initial siblings valid
  simp only [CSource.ReleaseHashRounds.path, guard, if_pos valid, ↓reduceIte, Bool.false_eq_true,
    BaseMode.path_eq, bind, pure, Option.bind_some]

/-- The embedding supplies entry points. The context and the callback
    functions come from the same public input and interpreter host. -/
structure ServicePCs where
  sighash : Nat
  digest : Nat
  chain : Option Nat
  domain : Nat
  schnorr : Nat
  transaction : Nat
  valueAt : Nat → Nat → Nat

def ServicePCs.bindHost (pc : ServicePCs) (ctx : Extensions.TxGet.Context) (user : Nat)
    (host : ReleaseMachine.Host) : Link.Services :=
  ⟨user, host.context, pc.sighash, pc.digest, pc.chain, pc.domain, pc.schnorr,
    host.domain, host.schnorr, pc.transaction, ctx⟩

open WalkBatch.Preflight.Replay in
/-- The installed table supplies the release transaction fields and
    the host functions at each instruction boundary. -/
theorem releaseServiceSteps {domain : Nat → Prop} {v caller : Registers}
    {pc owner workspace slots length lengths storage : Nat} {program : Bytes}
    {dir : ReleaseControl.Directory} {initial : RAM} {work : CSource.Charge.Work}
    {defs : List ReleaseControl.Routine} {act : Activation}
    (env : Setup domain v caller pc program workspace slots 520 initial work)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (user : Nat) (ports : ServicePCs) :
    let h := {host with program}
    let loc := act.locations dir
    ServiceSteps (releaseAt domain v caller pc owner program dir workspace 520 length initial work act)
      (ports.bindHost ctx user h) lengths storage
      ((Extensions.services ctx h).located loc) defs := by
  intro h loc
  exact env.serviceSteps (act := act) (svc := ports.bindHost ctx user h)
    (effects := (Extensions.services ctx h).located loc) (dir := dir) (defs := defs)
    (owner := owner) (length := length) (lengths := lengths) (storage := storage)
    rfl (releaseCurve ctx h loc) (releaseSchnorr ctx h loc) (releaseTimelock ctx h loc)
    (releaseChain ctx h loc)
    (releaseSighash ctx h loc)
    (releasePath ctx h loc)

open WalkBatch.Preflight.Replay in
theorem releaseRecords (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    RecordEffects ((Extensions.services ctx host).located dir) :=
  ⟨fun _ _ _ => ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

open WalkBatch.Preflight.Replay in
theorem releaseBank (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    BankEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords b kind id age st dst
  exact BankSemantics.release ords.head? b kind id age st dst

open WalkBatch.Preflight.Replay in
theorem releaseVerifyEqual (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    VerifyEqualEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b rhs st family assigned clean
  rw [releaseOrdinary (b := b) (args := rhs.wire) (baseOpcode (by rw [family]; decide) assigned)]
  have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
      ReleaseMachine.verifyEqual false ords.head? (b.toNat%16) := by
    have fam : (ReleaseMachine.family b).val = 12 := family
    simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire, ReleaseMachine.baseTarget]
  rw [ReleaseMachine.ordinary, op]
  exact VerifyEqualEffects.store ords.head? b rhs st clean

open WalkBatch.Preflight.Replay in
theorem releaseDigits (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    DigitsEffects ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b x lo extra hi off ok st family form clean
  have plain : Extensions.opcode b (x::lo::extra) = none :=
    basePlain (by rw [family]; decide) (by rintro rfl; contradiction)
  have packed : Extensions.Packing.operands b (x::lo::extra) =
      if ok then some (b,[hi,lo,off]) else none := by
    have other : b ≠ 0x54 := by rintro rfl; contradiction
    simp only [Extensions.Packing.operands, family, other, ↓reduceIte]
    cases form with
    | short => rfl
    | long off tag =>
      change (do
         let fields ← (do
           guard (x ≥ 30 ∨ off ≠ 0)
           pure [x,lo,off] : Option Bytes)
         pure (b,fields) : Option (UInt8 × Bytes)) = _
      by_cases valid : x ≥ 30 ∨ off ≠ 0 <;> simp [valid, guard, failure]
  simp only [ReleaseControl.Effects.located, Extensions.services, plain, packed]
  cases ok with
  | false => rfl
  | true =>
    have op : ReleaseMachine.execute host ords (dir.starts.1+pos) b =
        ReleaseMachine.digits false ords.head? (b.toNat%16) := by
      have fam : (ReleaseMachine.family b).val = 9 := family
      simp [ReleaseMachine.execute, fam, CSource.BaseExec.wire, ReleaseMachine.baseTarget]
    change ReleaseMachine.ordinary host ords (dir.starts.1+pos) b [hi,lo,off] st = _
    rw [ReleaseMachine.ordinary, op]
    exact DigitsEffects.store ords.head? b hi lo off st clean

open WalkBatch.Preflight.Replay in
theorem releaseSlice (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    SliceEffects host.program ((Extensions.services ctx host).located dir) := by
  constructor
  intro ords pos b args form raw f st route spec clean
  have store := SliceEffects.store host.program ords.head? b f st (SliceBounds.decode spec) clean
  have assigned : b ≠ 0x54 := by
    intro eq
    subst b
    cases route <;> contradiction
  cases route with
  | short family =>
    have plain : Extensions.opcode b args = none :=
      basePlain (by rw [family]; decide) (by rintro rfl; contradiction)
    simp only [ReleaseControl.Effects.located, Extensions.services, plain,
      Extensions.Packing.operands, assigned, family, ↓reduceIte]
    cases SliceOp.normalized spec with
    | valid expanded packed decoded ok =>
      rw [packed, if_neg (Bool.eq_false_iff.mp ok)]
      exact (NanoBase.WalkFields.shortSource host ords (dir.starts.1+pos) b expanded st f
        family (sliceSize decoded) decoded).trans store
    | invalidEncoding packed bad =>
      rw [packed, if_pos bad]
      rfl
    | invalidSource packed source scalar =>
      rw [packed, sliceResult.badSelector _ _ _ _ _ source scalar, ite_self]
      rfl
  | @policy kind form raw family tag =>
    obtain ⟨size, other, decoded, ok⟩ := SliceInstruction.policyFields tag spec
    have plain : Extensions.opcode b (kind::raw) = none := by
      have empty : Extensions.opcode b [] = none :=
        (show ∀ i : Fin 256, let h := UInt8.ofFin i
          h.toNat / 16 = 11 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
      simpa [Extensions.opcode, family, other] using empty
    have packed : Extensions.Packing.operands b (kind::raw) = some (b,kind::raw) := by
      rcases raw with _ | ⟨a, _ | ⟨d, _ | ⟨c, _ | ⟨x, _ | ⟨_,_⟩⟩⟩⟩⟩ <;> simp at size
      simp [Extensions.Packing.operands, assigned, family]
    simp only [ReleaseControl.Effects.located, Extensions.services, plain, packed, ok,
      Bool.false_eq_true, ↓reduceIte]
    exact (NanoBase.WalkFields.extendedSource host ords (dir.starts.1+pos) b kind raw st f
      family form tag (sliceSize decoded) decoded).trans store

open WalkBatch.Preflight.Replay in
theorem releaseProduct (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    ProductEffects ((Extensions.services ctx host).located dir) := by
  constructor
  · intro ords pos b high l r st family range clean
    rw [releaseOrdinary (policyOpcode (kind := high) family
      (by constructor <;> rintro rfl <;> exact absurd range (by decide)))]
    rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
      if_pos (show (ReleaseMachine.family b).val = 11 from family)]
    have plain : ReleaseSliceFields.policyForm high = none := by
      unfold ReleaseSliceFields.policyForm
      split <;> first | rfl | exact absurd range (by decide)
    have selected : ReleaseProduct.handles high = true := by
      simp [ReleaseProduct.handles, range.1, range.2]
    have short : high ≠ 12 := by rintro rfl; exact absurd range (by decide)
    simp only [ReleaseMachine.framed, StateT.run, ReleaseMachine.policy, bind, StateT.bind,
      ReleaseMachine.codeByte, pure, Option.bind_some, plain, selected, ↓reduceIte,
      ReleaseProduct.execute, short]
    exact ProductEffects.mulStore ords b high l r st clean
  intro ords pos b high l r c d st family clean
  rw [releaseOrdinary (policyOpcode (kind := 12) family (by decide))]
  rw [ReleaseMachine.ordinary, ReleaseMachine.execute,
    if_pos (show (ReleaseMachine.family b).val = 11 from family)]
  exact ProductEffects.muladdStore ords b high l r c d st clean

private theorem releaseVerify (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (dir : ReleaseControl.Directory) :
    VerifyEffects ((Extensions.services ctx host).located dir) := by
  intro ords pos sel st clean
  change (do
    let (_, u) ← (do
      let xs ← ReleaseMachine.source ords.head? sel
      guard (ReleaseWords.truth xs) : ReleaseMachine.Op Unit) {st with code := []}
    guard u.code.isEmpty
    return u) = _
  simp only [bind, StateT.bind, SourceOp.value.release, verifyCost]
  cases SourceOp.value st.registers st.banks ords.head? sel with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some]
    cases ReleaseWords.truth xs <;>
      simp [guard, failure, pure, StateT.failure, StateT.pure, meteredCost, clean]

/-- The retired headers terminate the scan even at end of input. Match
    the release frame to the Sail status from the linked group switch. -/
theorem release_success_headers (dir : ReleaseControl.Directory) (definition : Option Nat)
    (loops : Nat) (header : UInt8) (rest : Bytes) (marker : header = 0x5a ∨ header = 0x5b)
    {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    (byte : v 15 = header.toNat) (index : v 10 = 3) (low : v 13 = v 15 % 16)
    (entry : Ready s v (ptr (walkStep+82))) (ram : Covers s m domain)
    (rom : Link.Rodata domain dataAddress rodata m) :
    Extensions.reader dir definition loops header rest = some (.ordinary .success) ∧
      ∃ t, t 10 = 2 ∧ Link.AtPC text domain s 20 (walkStep+170) t m := by
  constructor
  · rcases marker with rfl | rfl <;> rfl
  apply timelock_dispatch _ index low entry ram rom
  rw [byte]
  rcases marker with rfl | rfl <;> decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_metered {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos cost ticks : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : PolicySpace (dequeView caller) (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+72) = caller 11)
    (counters : StreamCounters (dequeView caller) m length pos)
    (outer : readLE m 1 (dequeView caller 10+64) = 0)
    (ops : MeteredRange Tests.immediate [] 0 dir.main cost ticks)
    (remaining : length = pos + stream.length)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        FinishedPaths text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshMain v p (storageBytes dir) (caller 11) program.length
            dataAddress rodata.length)
          (Extensions.run ctx host program stream
            work.remaining.toNat).isSome) s :=
  deque_metered entry ram input space header apart stack decision base counters outer ops remaining
    (Extensions.services ctx) host
      ⟨fun _ _ => rfl, fun _ => rfl, releaseVerify ctx _ _, fun _ _ _ => rfl⟩

def serviceCalls (ports : Option ServicePCs) (user : Nat) (ctx : Extensions.TxGet.Context)
    (host : ReleaseMachine.Host) :=
  ports.map fun pc => pc.bindHost ctx user host

/-- A successful external allocation must leave the verifier table
    untouched when execution uses the service callbacks. -/
def TableApart (ports : Option ServicePCs) (svc : Option Link.Services) (table size owner : Nat) :=
  ∀ pc service, ports = some pc → svc = some service →
    (table+88 ≤ owner ∨ owner+size ≤ table) ∧ Input.TransactionFresh pc.valueAt service size owner

def BorrowedInputs (ports : Option ServicePCs) (svc : Option Link.Services)
    (table src len size owner : Nat) :=
  StreamApart src len owner size ∧ (owner ≠ 0 → TableApart ports svc table size owner)

/-- Require a main proof only if the first dispatch can be funded.
    With no ticks left an empty main can succeed, while any nonempty
    main must fail its first dispatch debit. -/
def FundedMain (ports : Option ServicePCs) (width : Nat) (program : List UInt8) (work : CSource.Charge.Work)
    (dir : ReleaseControl.Directory) :=
  ∀ fee, ReleaseDirectory.parse program = some (dir, fee) → fee < work.remaining.toNat →
    SourceRange (initialTest dir) [] 0 dir.main ∨ ports.isSome = true ∧ width = 520

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem release_sources {ports : Option ServicePCs} {user table baseAddr : Nat}
    {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos src : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (header : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (stack : MoveSpace domain (dequeView caller) (caller 11) program.length
      rodata.length workspace width)
    (decision : preflightDecision program work = .inr dir)
    (base : readLE m 8 (dequeView caller 10+72) = caller 11)
    (programLength : readLE m 8 (dequeView caller 10+80) = program.length)
    (external : readLE m 8 workspace = 0)
    (view : StreamView domain (dequeView caller) m src length pos stream)
    (outer : readLE m 1 (dequeView caller 10+64) = 0)
    (inactive : readLE m 1 (dequeView caller 10+65) = 0)
    (gap : workspace+workspaceSize slots width ≤ dequeView caller 2-execStackDepth ∨
      dequeView caller 2+22576 ≤ workspace)
    (endPtr : workspace+workspaceSize slots width < 2^64)
    (ops : FundedMain ports width program work dir)
    (fields : Input.ServiceFields domain (dequeView caller) m table)
    (sp : dequeView caller 2 = baseAddr-22576)
    (machine : dequeView caller 10 = baseAddr+80) (room : 22576 ≤ baseAddr)
    (streamRoom : src + length < 2^64)
    (streamSafe : StreamSafe (dequeView caller) workspace width src length)
    (streamWork : length ≠ 0 → AwayFromWorkspace workspace slots width src length)
    (below : 0x1cbb0 ≤ dequeView caller 2 - execStackDepth)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (callbacks : ∀ pc, ports = some pc →
      Input.ServiceInput domain baseAddr workspace slots width table m (pc.bindHost ctx user host) pc.valueAt) :
    let v := dequeView caller
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites v a (arenaReference v caller m program work) ∧
        ResultPaths (serviceCalls ports user ctx host) text domain back v caller pc a routineScanSite workspace slots width dir
          (fun p => FreshSources domain v p dir (caller 11) program.length
            dataAddress rodata.length workspace slots width ∧
              BorrowedInputs ports (serviceCalls ports user ctx host) table (readLE m 8 (v 10+40)) length
                (storageBytes dir) p) m work
          (Extensions.run ctx host program stream
            work.remaining.toNat)) s := by
  have counters := view.toStreamCounters
  have remaining := view.remaining
  obtain ⟨fee, _, _, parsed, enough, _⟩ := preflightDecision.complete decision
  by_cases stop : fee = work.remaining.toNat ∧ dir.main ≠ []
  · rw [stop.1] at parsed
    have failed : Extensions.run ctx host program stream work.remaining.toNat = none :=
      preflightDecision.depleted decision stop.2 parsed (Extensions.services ctx) (noWork ctx) host stream
    rw [failed]
    apply (deque_main entry ram input space header).map
    intro back run
    exact run.finishSources input space header apart decision parsed base counters outer inactive
      (SourceExecution.spent exec_finish walk_debit input.toDequeCaller stop.2)
  have proof : SourceRange (initialTest dir) [] 0 dir.main ∨ ports.isSome = true ∧ width = 520 := by
    by_cases empty : dir.main = []
    · exact .inl (by rw [empty]; exact .metered .nil)
    exact ops fee parsed (Nat.lt_of_le_of_ne enough (fun eq => stop ⟨eq, empty⟩))
  have meter : MeteredEffects ((Extensions.services ctx {host with program}).located dir) :=
    ⟨fun _ _ => rfl, fun _ => rfl, releaseVerify ctx _ _, fun _ _ _ => rfl⟩
  rcases proof with range | ⟨enabled, resident⟩
  · exact deque_sources entry ram input space header apart stack decision base counters outer
      inactive gap (by unfold workspaceSize at endPtr; omega) range remaining (Extensions.services ctx) host meter
  obtain ⟨pc', rfl⟩ := Option.isSome_iff_exists.mp enabled
  subst width
  have installed := callbacks pc' rfl
  let svc := pc'.bindHost ctx user host
  let env : WalkBatch.Preflight.Replay.Setup domain (dequeView caller) caller pc program workspace
      slots 520 m work := ⟨input, space, apart, stack, gap, endPtr, programLength, external⟩
  apply (deque_main entry ram input space header).map
  intro back run
  refine run.finishSources (svc := some svc) (extra := TableApart (some pc') (some svc) table (storageBytes dir))
    input space header apart decision parsed base counters outer inactive
    (WalkBatch.Preflight.Replay.Setup.sources (services := (Extensions.services ctx))
      (host := host) env decision parsed
      view streamRoom streamSafe streamWork fields.curve fields.cache ?_)
  intro owner lengths storage defs ready plan fresh act e fx routines
  have unit : MeteredEffects ((Extensions.services ctx {host with program}).located
      (act.locations dir)) :=
    ⟨fun _ _ => rfl, fun _ => rfl, releaseVerify ctx _ _, fun _ _ _ => rfl⟩
  refine env.steps (act := act) (owner := owner)
    (lengths := lengths) (storage := storage) (svc := svc) rfl decision parsed ready unit
    (releaseConstant ctx _ _)
    (releaseNot ctx _ _) (releaseSize ctx {host with program} (act.locations dir))
    (WalkBatch.Preflight.Replay.AluEffects.release ctx _ _)
    (WalkBatch.Preflight.Replay.UnaryEffects.release ctx _ _) (releasePair ctx _ _)
    (releaseBytes ctx _ _) (releaseArith ctx _ _) (releaseProduct ctx _ _)
    (releaseSlice ctx {host with program} (act.locations dir)) (releaseJoinBits ctx _ _)
    (releaseDigits ctx _ _) (releaseRead ctx _ _) (releaseArg ctx _ _)
    (releaseLoad ctx _ _) (releasePack ctx _ _) (releaseReduction ctx _ _) (releaseVerifyEqual ctx _ _)
    (releaseBank ctx _ _) ?_ (releaseServiceSteps (act := act) env ctx host user pc') ?_ (releaseRecords ctx _ _) routines
  · intro current view
    exact env.extensionBody (act := act) {host with program} (act.locations dir) view
      (installed.values.installed sp machine room plan (fun live => (fresh live pc' svc rfl rfl).2))
      (env.streamBody (act := act) below installed.sha)
      (env.tapBody (act := act) below)
  exact installed.table.installed fields.table sp machine room rfl plan
    (fun live => (fresh live pc' svc rfl rfl).1)

/-- The five consecutive uint32_t fields of an RsResult. -/
def readReceipt (m : RAM) (base : Nat) : PooledEntry.Receipt :=
  ⟨(readLE m 4 base).toUInt32, (readLE m 4 (base+4)).toUInt32,
    (readLE m 4 (base+8)).toUInt32, (readLE m 4 (base+12)).toUInt32,
    (readLE m 4 (base+16)).toUInt32⟩

/-- verify_input initializes the activity counters before paying for
    the program. The entry receipt includes that payment. -/
theorem release_receipt {v : Registers} {m a : RAM} {st : ReleaseMachine.State}
    (entry : PooledEntry.Receipt)
    (zero : readLE m 4 (v 10+24) = 0) (calls : readLE m 4 (v 10+28) = 0)
    (blocks : readLE m 4 (v 10+32) = 0)
    (words : ResultWords v m ⟨entry.spent, entry.remaining⟩ st a) :
    readReceipt a (v 10+16) = ReleaseInterpreter.bodyReceipt entry st := by
  have cast (x : UInt32) : x.toNat.toUInt32 = x := UInt32.ofNat_toNat
  have add (n : Nat) : (0 : Nat).toUInt32+n.toUInt32 = n.toUInt32 := UInt32.zero_add _
  unfold readReceipt
  rw [words.spent, words.remaining, words.dispatched, words.hashCalls, words.hashBlocks]
  simp only [addCounter, zero, calls, blocks, add, cast]
  rfl

/-- Failure leaves the public receipt and balance at zero. -/
def PooledAnswer (domain : Nat → Prop) (s : Cpu) (r : Registers)
    (result : Option PooledEntry.Receipt) :=
    ∃ fuel t regs a, Link.Runs text fuel s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = result.isSome.toNat ∧ Covers t a domain ∧
      readLE a 4 (r 15) = ((result.map PooledEntry.Receipt.remaining).getD 0).toNat ∧
      (result = none → Input.ZeroReceipt r a) ∧
      (r 16 ≠ 0 → ∀ receipt, result = some receipt → readReceipt a (r 16) = receipt)

/-- Project the actual return register, balance and optional receipt onto
    the caller-visible release observation, including every failure word. -/
theorem PooledAnswer.observation {domain : Nat → Prop} {s : Cpu} {r : Registers}
    {e : PooledEntry.Input} {ticks : UInt32} {svc : PooledEntry.Services}
    (answer : PooledAnswer domain s r (PooledEntry.verifyInput e ticks svc)) :
    let expected := PooledEntry.pooled e ticks svc
    ∃ fuel t regs a, Link.Runs text fuel s t ∧ Ready t regs (BitVec.ofNat 64 (r 1)) ∧
      Preserved r regs ∧ regs 10 = expected.ok.toNat ∧ Covers t a domain ∧
      readLE a 4 (r 15) = expected.balance.toNat ∧
      (r 16 ≠ 0 → readReceipt a (r 16) = expected.result) := by
  obtain ⟨fuel, t, regs, a, run, ready, held, bit, ram, balance, failed, copied⟩ := answer
  unfold PooledEntry.pooled
  cases done : PooledEntry.verifyInput e ticks svc with
  | none =>
    rw [done] at bit balance failed
    refine ⟨fuel, t, regs, a, run, ready, held, bit, ram, balance, ?_⟩
    intro present
    have zero := (failed rfl).words present
    have first := zero 0 (by decide)
    rw [Nat.add_zero] at first
    unfold readReceipt
    rw [first, zero 4 (by decide), zero 8 (by decide),
      zero 12 (by decide), zero 16 (by decide)]
    rfl
  | some receipt =>
    rw [done] at bit balance
    exact ⟨fuel, t, regs, a, run, ready, held, bit, ram, balance, fun h => copied h receipt done⟩

open Verifier.Pooled in
/-- Use the deque result after free. Compare the balance and the optional
    public output all the way through both returns. The input and pooled
    frame assumptions describe memory at the deque continuation. -/
theorem pooled_after_deque {domain : Nat → Prop} {s : Cpu} {r w : Registers}
    {initial m : RAM} {base p : Nat} {answer : Option ReleaseMachine.State}
    (entry : PooledEntry.Receipt)
    (machine : w 10 = base+80)
    (zero : readLE initial 4 (w 10+24) = 0) (calls : readLE initial 4 (w 10+28) = 0)
    (blocks : readLE initial 4 (w 10+32) = 0)
    (deque : CallerResult text domain s w (inputBase+209) m answer.isSome)
    (words : ∀ st, answer = some st →
      ResultWords (dequeView w) initial ⟨entry.spent, entry.remaining⟩ st m)
    (h : Input.PooledFrame domain base r m) (fixed : Input.Fixed base (args r) w)
    (workspace : readLE m 8 (base+48) = p) (resident : Input.Resident domain base p m) :
    let result := if Input.workspaceOK m p then answer.map (ReleaseInterpreter.bodyReceipt entry)
      else none
    PooledAnswer domain s r result := by
  obtain ⟨fuel, t, regs, a, run, ready, preserved, bit, ram, post⟩ :=
    h.run deque fixed workspace resident
  have body (st : ReleaseMachine.State) (eq : answer = some st) :
      readReceipt m (base+96) = ReleaseInterpreter.bodyReceipt entry st := by
    have receipt := release_receipt (v := dequeView w) entry zero calls blocks (words st eq)
    change readReceipt m (w 10+16) = _ at receipt
    rw [machine] at receipt
    exact receipt
  refine ⟨fuel, t, regs, a, run, ready, preserved, ?_, ram, ?_, ?_, ?_⟩
  · rw [bit]
    cases Input.workspaceOK m p <;> cases answer <;> rfl
  · rw [post.ticks]
    cases good : Input.workspaceOK m p
    · rfl
    cases answer with
    | none => rfl
    | some st =>
      change readLE m 4 (base+100) = (ReleaseInterpreter.bodyReceipt entry st).remaining.toNat
      rw [← body st rfl]
      exact (UInt32.toNat_ofNat_of_lt' (read_fits m 4 (base+100))).symm
  · intro failure
    apply post.failed
    cases status : Input.workspaceOK m p <;> cases answer <;> first | rfl | simp [status] at failure
  intro present receipt success
  split at success
  · rename_i good
    obtain ⟨st, eq, rfl⟩ := Option.map_eq_some_iff.mp success
    have copied := post.receipt present (by simp [good, eq])
    have first := copied 0 (by decide)
    rw [Nat.add_zero, Nat.add_zero] at first
    rw [← body st eq]
    unfold readReceipt
    rw [first, copied 4 (by decide), copied 8 (by decide),
      copied 12 (by decide), copied 16 (by decide)]
  contradiction

def PooledFree (domain : Nat → Prop) (s : Cpu) (r w : Registers) (base p owner : Nat)
    (result : Option PooledEntry.Receipt) :=
    let v := dequeView w
    ∃ fuel u a, Link.AtPC text domain s fuel 49159 u a ∧
      u 10 = owner ∧ u 1 = address (routineScanSite+287) ∧
      ∀ back t z, Ready back t (ptr (routineScanSite+287)) → Covers back z domain → Restores u t →
        (∀ k, v 2+20544 ≤ k → k < v 2+22576 → z k = a k) →
        (∀ k, v 10+16 ≤ k → k < v 10+36 → z k = a k) →
        Input.CallerMemory base p a z →
        (r 16 ≠ 0 → ∀ k, r 16 ≤ k → k < r 16+20 → z k = a k) →
        PooledAnswer domain back r result

open Verifier.Pooled in
/-- For any source main, both frame contracts are needed only
    at deque entry. Recover them from the write bounds and require the
    host free call to preserve the live caller data. -/
theorem pooled_source_return {domain : Nat → Prop} {s : Cpu} {r w : Registers}
    {m : RAM} {base p width owner size : Nat} {answer : Option ReleaseMachine.State}
    (entry : PooledEntry.Receipt)
    (machine : w 10 = base+80)
    (zero : readLE m 4 (w 10+24) = 0) (calls : readLE m 4 (w 10+28) = 0)
    (blocks : readLE m 4 (w 10+32) = 0)
    (frame : Input.PooledFrame domain base r m) (fixed : Input.Fixed base (args r) w)
    (workspace : readLE m 8 (base+48) = p) (resident : Input.Resident domain base p m)
    (space : Input.Separate base p width owner size)
    (workSafe : Input.OutsideOutput r p (3080+15*width))
    (fresh : Input.OutsideOutput r (bankBase p width owner) size)
    (done : ResultAtFree text domain s (dequeView w) w (inputBase+209) routineScanSite
      owner p width size m ⟨entry.spent, entry.remaining⟩ answer) :
    PooledFree domain s r w base p owner
      (if Input.workspaceOK m p then answer.map (ReleaseInterpreter.bodyReceipt entry) else none) := by
  obtain ⟨fuel, u, a, hit, arg, link, kept, resume⟩ := done.resume
  refine ⟨fuel, u, a, hit, arg, link, ?_⟩
  intro back t z ready ram abi spills receipt host output
  obtain ⟨deque, words⟩ := resume back t z ready ram abi spills receipt
  have preserved := (space.caller fixed.sp machine kept).trans host
  have blank := frame.cleared.execution fixed.sp machine space.room frame.receiptSafe
    workSafe (.inr fresh) kept
  obtain ⟨pointer, data, status⟩ := preserved.finish workspace resident
  rw [← status]
  exact pooled_after_deque (answer := answer) entry machine zero calls blocks
    deque words (frame.keep preserved.stack (blank.keep output)) fixed pointer data

def PooledExecution (ports : Option ServicePCs) (svc : Option Link.Services)
    (domain : Nat → Prop) (s : Cpu) (r w : Registers) (m : RAM)
    (base p slots width src len : Nat) (program : List UInt8)
    (entry : PooledEntry.Receipt) (result : Option PooledEntry.Receipt) :=
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites (dequeView w) a (arenaReference (dequeView w) w m program
        ⟨entry.spent, entry.remaining⟩) ∧
        match preflightDecision program ⟨entry.spent, entry.remaining⟩ with
        | .inl _ => PooledAnswer domain back r result
        | .inr dir => Input.PooledPaths svc domain back a base (r 11) p slots width dir
          (fun owner => FreshSources domain (dequeView w) owner dir (w 11) program.length
            dataAddress rodata.length p slots width ∧
            BorrowedInputs ports svc (r 11) src len (storageBytes dir) owner ∧
            Input.OutsideOutput r owner (storageBytes dir))
          (fun cpu => PooledAnswer domain cpu r none)
          (fun cpu owner => PooledFree domain cpu r w base p owner result)) s

open Verifier.Pooled in
/-- Check both verdicts from deque entry out through the pooled wrapper.
    An early verdict returns directly, including SUCCESS during the scan.
    A null allocation or failed workspace check still returns false. -/
theorem pooled_sources {ports : Option ServicePCs} {user : Nat} {domain : Nat → Prop} {w r : Registers} {s : Cpu}
    {m : RAM} {p base slots width length pos src : Nat} {program stream : List UInt8}
    (entry : PooledEntry.Receipt) (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (ready : Ready s w (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView w) w (inputBase+209) m program dataAddress rodata
      ⟨entry.spent, entry.remaining⟩ p)
    (space : ArenaSpace domain (dequeView w) p slots width)
    (header : ArenaHeader m p slots width)
    (apart : WorkspaceSeparation p slots width (w 11) program.length dataAddress rodata.length)
    (stack : MoveSpace domain (dequeView w) (w 11) program.length rodata.length p width)
    (origin : readLE m 8 (w 10+72) = w 11)
    (programLength : readLE m 8 (w 10+80) = program.length)
    (view : StreamView domain (dequeView w) m src length pos stream)
    (outer : readLE m 1 (w 10+64) = 0) (inactive : readLE m 1 (w 10+65) = 0)
    (gap : p+workspaceSize slots width ≤ dequeView w 2-execStackDepth ∨ base+512 ≤ p)
    (endPtr : p+workspaceSize slots width < 2^64)
    (supported : ∀ dir, preflightDecision program ⟨entry.spent, entry.remaining⟩ = .inr dir →
      FundedMain ports width program ⟨entry.spent, entry.remaining⟩ dir)
    (streamRoom : src + length < 2^64)
    (streamStack : length ≠ 0 → Input.OutsideInput base src length)
    (streamWork : length ≠ 0 → AwayFromWorkspace p slots width src length)
    (fields : Input.ServiceFields domain (dequeView w) m (r 11))
    (below : 0x1cbb0 ≤ base - 22576 - execStackDepth)
    (callbacks : ∀ pc, ports = some pc →
      Input.ServiceInput domain base p slots width (r 11) m (pc.bindHost ctx user host) pc.valueAt)
    (machine : w 10 = base+80)
    (zero : readLE m 4 (w 10+24) = 0) (calls : readLE m 4 (w 10+28) = 0)
    (blocks : readLE m 4 (w 10+32) = 0)
    (frame : Input.PooledFrame domain base r m) (fixed : Input.Fixed base (args r) w)
    (workspace : readLE m 8 (base+48) = p)
    (external : readLE m 8 p = 0)
    (workSafe : Input.OutsideOutput r p (workspaceSize slots width)) :
    let answer := Extensions.run ctx host program stream entry.remaining.toNat
    PooledExecution ports (serviceCalls ports user ctx host) domain s r w m base p slots width
      src length program entry
      (if Input.workspaceOK m p then answer.map (ReleaseInterpreter.bodyReceipt entry)
       else none) := by
  have top := input.top.trans fixed.sp
  have low := input.low
  have room := space.headerSize
  have offset : dequeView w 2 = base-22576 := by omega
  have cells : 3080+15*width ≤ workspaceSize slots width := Nat.le_add_right _ _
  have separate : Input.Separate base p width 0 0 :=
    ⟨by omega, by omega, by simp only [bankBase, if_true, residentBase]; omega, .inl rfl⟩
  have resident : Input.Resident domain base p m := by
    refine ⟨by omega, ?_, space.fits, by omega, ?_, external⟩
    · exact fun k lo hi => input.stack k (by omega) (by omega)
    exact fun k lo hi => space.mapped k lo (by omega)
  unfold PooledExecution
  cases decision : preflightDecision program ⟨entry.spent, entry.remaining⟩ with
  | inl ok =>
    apply (deque_main ready ram input space header).map
    intro back run
    unfold MainEntry at run
    rw [decision] at run
    obtain ⟨_, _, a, writes, hit, saved, verdict⟩ := run
    refine ⟨a, writes, ?_⟩
    have kept : CallerBytes (dequeView w) p width 0 0 m a := fun _ live _ => live.preflight writes
    have preserved := separate.caller fixed.sp machine kept
    have blank := frame.cleared.execution fixed.sp machine separate.room frame.receiptSafe
      workSafe.cells (.inl rfl) kept
    obtain ⟨pointer, data, status⟩ := preserved.finish workspace resident
    rw [← status]
    refine pooled_after_deque (answer := Extensions.run ctx host program stream
      entry.remaining.toNat) entry machine zero calls blocks ?_ ?_
      (frame.keep preserved.stack blank) fixed pointer data
    · have bit := preflightDecision.returned decision (Extensions.services ctx) host stream
      exact ⟨_, _, saved, verdict.trans (congrArg Bool.toNat bit.symm), hit⟩
    exact preflightDecision.words decision input.toDequeCaller writes
      (Extensions.services ctx) host stream
  | inr dir =>
    have ops := supported dir decision
    have streamSafe := StreamSafe.pooled (by omega : 22576 ≤ base) fixed.sp machine
      streamStack streamWork
    have run := release_sources ready ram input space header apart stack decision origin
      programLength external view outer inactive (by omega) endPtr ops fields offset machine (by omega)
      streamRoom streamSafe streamWork (by rw [offset]; exact below) ctx host callbacks
    apply Link.ThroughFills.map run
    intro back state
    obtain ⟨a, writes, paths⟩ := state
    rw [view.pointer] at paths
    refine ⟨a, writes, Input.liftPaths r (extra := BorrowedInputs ports (serviceCalls ports user ctx host)
      (r 11) src length (storageBytes dir))
      ((read_same _ _ (input.tableAfterScan space writes)).trans fields.table)
      machine separate (by omega) workSafe paths ?_ ?_⟩
    · intro cpu failed
      have cleared := separate.cleared fixed.sp machine writes
      have blank := frame.cleared.allocation fixed.sp machine separate.room frame.receiptSafe
        workSafe.cells.header writes
      obtain ⟨saved, pointer, data⟩ := cleared.failed separate frame workspace resident blank
      have returned := pooled_after_deque (answer := none) entry machine zero calls blocks
        failed (by simp) saved fixed pointer data
      simpa using returned
    intro cpu owner fresh extra done
    exact pooled_source_return entry machine zero calls blocks frame fixed workspace resident fresh
      workSafe.cells extra done

/-- A scan that returns directly needs no main execution witness. -/
def SupportedMain (ports : Option ServicePCs) (width : Nat) (program : List UInt8) (ticks : UInt32) :=
  let work := Input.entryWork program.length ticks
  ∀ dir, preflightDecision program work = .inr dir → FundedMain ports width program work dir

theorem SupportedMain.ofBytes {ports : Option ServicePCs} {width : Nat} {program : List UInt8} {ticks : UInt32}
    (checked : programBytes program = true) : SupportedMain ports width program ticks :=
  fun dir live _ _ _ => .inl (programBytes.sound checked dir live)

/-- At full register width the linked service table suffices for
    every program. Preflight and dynamic admission decide which
    definitions run, including nested calls and repeated records. -/
theorem SupportedMain.ofServices {pc : ServicePCs} {program : List UInt8} {ticks : UInt32} :
    SupportedMain (some pc) 520 program ticks :=
  fun _ _ _ _ _ => .inr ⟨rfl, rfl⟩

/-- Compare the real pooled entry, including its receipt construction.
    Authentication and workspace finalization are the observed outcomes.
    The allocation contract still allows an out-of-memory return. -/
def PooledProgram (ports : Option ServicePCs) (user : Nat) (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base p slots width wire src : Nat) (e : PooledEntry.Input) (ticks : UInt32)
    (ok : Bool) (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) :=
  let services := ReleaseInterpreter.bodyServices (Extensions.run ctx) host
    (fun _ _ _ => ok) (Input.workspaceOK m p)
  let result := PooledEntry.verifyInput e ticks services
  match (if ok then PooledEntry.atEntry e.decoded.length ticks else none) with
  | none => PooledAnswer domain s r result
  | some entry => ∃ t a cpu, Input.SetupWrites base a m ∧
      Link.Runs text 37 s cpu ∧ Ready cpu t (ptr (routineScanSite-365)) ∧ Covers cpu a domain ∧
      t 2 = base ∧ t 10 = base+80 ∧ t 11 = wire ∧ inputStackDepth ≤ base ∧
      PooledExecution ports (serviceCalls ports user ctx host) domain cpu r t a base p slots width
        src e.stream.length e.decoded entry result

private theorem denied {domain : Nat → Prop} {s : Cpu} {r : Registers}
    (rejected : Input.Rejected domain s r) : PooledAnswer domain s r none := by
  obtain ⟨fuel, t, regs, a, run, ready, held, bit, ram, zero, blank⟩ := rejected
  exact ⟨fuel, t, regs, a, run, ready, held, bit, ram, zero, fun _ => blank, by simp⟩

/-- Preflight and opcode hypotheses apply only when both earlier tests
    succeed. Neither a failed authentication nor a depleted entry budget
    needs any directory or instruction semantics. -/
theorem pooled_program {ports : Option ServicePCs} {user : Nat} {domain : Nat → Prop} {s : Cpu} {r : Registers} {m : RAM}
    {base p wire slots width src : Nat} {e : PooledEntry.Input} {ticks : UInt32} {ok : Bool}
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (valid : e.admissible ticks = true)
    (layout : Input.Layout domain base (r 11) p wire slots width e.decoded dataAddress rodata m)
    (workSafe : Input.OutsideOutput r p (workspaceSize slots width))
    (streamRoom : src + e.stream.length < 2^64)
    (streamStack : e.stream.length ≠ 0 → Input.OutsideInput base src e.stream.length)
    (streamWork : e.stream.length ≠ 0 → AwayFromWorkspace p slots width src e.stream.length)
    (below : 0x1cbb0 ≤ base - 22576 - execStackDepth)
    (run : Input.AfterAuth domain s r m base p wire slots width src (r 11) e.stream e.decoded ticks ok)
    (callbacks : ok = true → Compute.entry e.decoded.length ≤ ticks.toNat →
      ∀ pc, ports = some pc →
        Input.ServiceInput domain base p slots width (r 11) m (pc.bindHost ctx user host) pc.valueAt)
    (supported : ok = true → Compute.entry e.decoded.length ≤ ticks.toNat →
      SupportedMain ports width e.decoded ticks) :
    PooledProgram ports user domain s r m base p slots width wire src e ticks ok ctx host := by
  unfold Input.AfterAuth at run
  split at run
  · rename_i paid
    obtain ⟨rfl, enough⟩ := paid
    obtain ⟨t, a, same, funded, view, services⟩ := run
    obtain ⟨cpu, steps, ready, ram⟩ := funded.hit
    have safe := layout.keep same.frame
    let work := Input.entryWork e.decoded.length ticks
    let entry : PooledEntry.Receipt := { spent := work.spent, remaining := work.remaining }
    have price : PooledEntry.atEntry e.decoded.length ticks = some entry := by
      rw [PooledEntry.atEntry_eq, if_pos enough]
      rfl
    have body := pooled_sources (stream := e.stream) entry ctx host ready ram funded.input
      funded.space safe.header (funded.arg.symm ▸ safe.apart) (funded.arg.symm ▸ funded.stack)
      (funded.origin.trans funded.arg.symm) funded.programLength view funded.outer funded.inactive
      funded.gap safe.capacity (supported rfl enough) streamRoom streamStack streamWork services below
      (fun pc on => (callbacks rfl enough pc on).keep same.frame) funded.machine
      funded.dispatches funded.calls funded.blocks funded.frame funded.fixed funded.workspace
      safe.external workSafe
    have result : PooledEntry.verifyInput e ticks
        (ReleaseInterpreter.bodyServices (Extensions.run ctx) host
          (fun _ _ _ => true) (Input.workspaceOK m p)) =
        if Input.workspaceOK m p then
          (Extensions.run ctx host e.decoded e.stream entry.remaining.toNat).map
            (ReleaseInterpreter.bodyReceipt entry)
        else none := by
      simp [PooledEntry.verifyInput, valid, guard, ReleaseInterpreter.bodyServices, price]
      cases Input.workspaceOK m p <;>
        cases Extensions.run ctx host e.decoded e.stream entry.remaining.toNat <;> rfl
    simp only [PooledProgram, ↓reduceIte, price, result]
    dsimp only at body
    rw [layout.status same.frame] at body
    exact ⟨t, a, cpu, same, steps, ready, ram, funded.fixed.sp, funded.machine, funded.arg,
      layout.room, body⟩
  rename_i failed
  cases ok
  · simp [PooledProgram, PooledEntry.verifyInput, valid, guard, ReleaseInterpreter.bodyServices]
    exact denied run
  have short : ¬ Compute.entry e.decoded.length ≤ ticks.toNat := fun le => failed ⟨rfl, le⟩
  have price : PooledEntry.atEntry e.decoded.length ticks = none := by
    rw [PooledEntry.atEntry_eq, if_neg short]
  simpa [PooledProgram, PooledEntry.verifyInput, valid, guard, ReleaseInterpreter.bodyServices,
    price] using denied run

/-- Spans observed by the host at the call site. An absent annex is
    represented by a null pointer and length zero. -/
structure CallbackData (domain : Nat → Prop) (base wire : Nat) (w : Registers)
    (m : RAM) (e : PooledEntry.Input) : Prop where
  program : Input.AuthSpan domain base wire e.decoded.length e.decoded m
  control : Input.AuthSpan domain base (w 5) (w 14) e.control m
  annex : Input.AuthSpan domain base (w 7) (w 6) (e.annex.getD []) m
  absent : e.annex = none → w 7 = 0

/-- Standalone entry authenticates the exact descriptor bytes before
    reserving their compute budget. A direct input uses the same length for
    decoded and transmitted bytes. No balance is loaded from the caller. -/
theorem standalone_authenticate {domain : Nat → Prop} {s : Cpu} {r : Registers} {m : RAM}
    {base pc : Nat} {refs : Input.Pointers} {e : PooledEntry.Input}
    (ready : Ready s r (ptr 0)) (ram : Covers s m domain)
    (bounds : Input.DirectBounds domain base pc r)
    (input : Input.DirectWitness domain base r (initial m (standaloneArgs r)) refs
      e.stream.length e.decoded.length e.control e.annex)
    (program : Input.AuthSpan domain base refs.wire e.decoded.length e.decoded
      (initial m (standaloneArgs r)))
    (direct : e.transmittedLength = e.decoded.length)
    (small : e.physical ≤ 4000000)
    (annex : Input.annexOK e.annex = true)
    (bound : e.control.length ≤ 4097) (size : e.control.length % 32 = 1)
    (head : e.control.head? = some 0xdb) (outside : code.length ≤ refs.callback) :
    ∃ w a, Input.FrameWrites base a (initial m (standaloneArgs r)) ∧
      Input.Stack domain base (standaloneArgs r) pc a ∧
      CallbackData domain base refs.wire w a e ∧
      Input.SavedArgs a base w refs.wire e.decoded.length ∧
      w 29 = e.physical ∧ w 15 = 0 ∧ w 16 = r 14 ∧
      w 10 = r 10 ∧ w 11 = r 11 ∧ w 12 = r 12 ∧
      Input.ThroughAuth text domain s a w inputBase refs.callback refs.user refs.wire
        e.decoded.length (fun ok back => ∃ t,
          Input.AuthReturn domain base inputBase (standaloneArgs r) a refs.wire ok back t) := by
  have price : Input.physical e.stream.length e.decoded.length e.control.length e.annex = e.physical := by
    unfold PooledEntry.Input.physical
    rw [direct]
    rfl
  have fits := Nat.le_trans (Nat.le_of_eq price) small
  obtain ⟨_, _, same, measured⟩ := bounds.measure ready ram input fits
  obtain ⟨w, z, saved, site⟩ := measured.select input same annex
  obtain ⟨writes, fields, called⟩ := site.authenticate input saved fits bound size head outside
  have kept := writes.frame.trans saved
  have stack := site.stack.keep (a := Input.authRAM z base (Input.declaredRegs w))
    (fun k lo _ => writes k (by omega))
  refine ⟨_, _, kept, stack, ?_, fields, site.sum.trans price, site.pool, site.output,
    site.workspace, site.verifier, site.items, called⟩
  refine ⟨program.keep kept, ?_, ?_, ?_⟩
  · change Input.AuthSpan domain base (w 5) (w 14) e.control _
    rw [site.leaf, site.size]
    exact input.leaf.keep kept
  · change Input.AuthSpan domain base (w 7) (w 6) (e.annex.getD []) _
    rw [site.extra, site.annexLen]
    exact input.payload.keep kept
  intro none
  have extra := input.extra
  rw [none] at extra
  exact site.extra.trans extra.2

open Verifier.Pooled in
/-- Start before the control length check. The caller supplies the
    results of the witness loop and the saved stack frames. For either
    callback reply the comparison uses the bytes passed to the host. -/
theorem pooled_control {ports : Option ServicePCs} {domain : Nat → Prop} {s : Cpu} {r w : Registers} {m : RAM}
    {base wire slots width fuel callback user src : Nat} {e : PooledEntry.Input} {ticks : UInt32}
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (hit : Link.AtPC text domain s fuel (inputBase+105) w m)
    (frame : Input.PooledStack domain base r m) (fixed : Input.Fixed base (args r) w)
    (valid : e.admissible ticks = true) (physical : w 29 = e.physical)
    (auth : Input.AuthInput domain base (Input.declaredRegs w) m callback user wire
      e.decoded.length ticks)
    (outside : code.length ≤ callback)
    (output : w 16 = Verifier.Pooled.frame r+4) (balance : w 15 = r 15)
    (verifier : w 11 = r 11) (safe : r 15+4 ≤ base ∨ base+464 ≤ r 15)
    (mapped : r 16 ≠ 0 → Mapped domain 20 (r 16))
    (stream : Input.StreamSource domain base m (w 12) src e.stream)
    (streamRoom : src + e.stream.length < 2^64)
    (streamStack : e.stream.length ≠ 0 → Input.OutsideInput base src e.stream.length)
    (streamWork : e.stream.length ≠ 0 → AwayFromWorkspace (w 10) slots width src e.stream.length)
    (control : Input.AuthSpan domain base (w 5) (w 14) e.control m)
    (annex : Input.AuthSpan domain base (w 7) (w 6) (e.annex.getD []) m)
    (absent : e.annex = none → w 7 = 0)
    (layout : Input.Layout domain base (r 11) (w 10) wire slots width e.decoded dataAddress rodata m)
    (workSafe : Input.OutsideOutput r (w 10) (workspaceSize slots width))
    (below : 0x1cbb0 ≤ base - 22576 - execStackDepth)
    (callbacks : Compute.entry e.decoded.length ≤ ticks.toNat → ∀ pc, ports = some pc →
      Input.ServiceInput domain base (w 10) slots width (r 11) m (pc.bindHost ctx user host) pc.valueAt)
    (supported : Compute.entry e.decoded.length ≤ ticks.toNat → SupportedMain ports width e.decoded ticks) :
    let a := Input.authRAM m base w
    Mapped domain 4 (r 15) ∧ (r 16 ≠ 0 → Mapped domain 20 (r 16)) ∧
    CallbackData domain base wire w a e ∧
    Input.ThroughAuth text domain s a w inputBase callback user wire e.decoded.length
      (fun ok back => Link.ThroughFills text domain (fun cpu =>
        PooledProgram ports user domain cpu r a base (w 10) slots width wire src e ticks ok ctx host) back) := by
  have checks := valid
  simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨_, bound⟩, size⟩, head⟩, cap⟩, fits⟩ := checks
  obtain ⟨access, tag⟩ := control.declared head
  obtain ⟨next, live⟩ := input_auth_leaf.run verifier_image hit fixed
    (control.length ▸ bound) (control.length ▸ size) access tag
  have ratio : e.decoded.length ≤ 16 * Input.declaredRegs w 29 := by
    change e.decoded.length ≤ 16 * w 29
    rw [physical]
    exact fits
  have table : Input.declaredRegs w 11 = r 11 := verifier
  have called := frame.authenticate next live auth outside cap ratio output balance safe stream
    (table.symm ▸ layout)
  have same : Input.FrameWrites base (Input.authRAM m base w) m := Input.authRAM.keep.frame
  have data := layout.keep same
  refine ⟨by rw [← balance]; exact auth.mapped, mapped,
    ⟨data.programSpan, control.keep same, annex.keep same, absent⟩, ?_⟩
  obtain ⟨n, t, reached, request, resume⟩ := called
  refine ⟨n, t, reached, ⟨request.link, request.context, request.program, request.length,
    request.control, request.controlLen, request.annex, request.annexLen⟩, ?_⟩
  intro ok back u ready ram sameRegs answer
  have result := resume ok back u ready ram sameRegs answer
  rw [table] at result
  exact result.map fun _ run =>
    pooled_program ctx host valid data workSafe streamRoom streamStack streamWork below run
      (fun _ enough pc on => (callbacks enough pc on).keep same) (fun _ => supported)

open Verifier.Pooled in
/-- A failed control, tick cap or expansion check returns to the
    pooled caller without invoking any service. Earlier item sizing
    and the optional annex check have already succeeded. -/
theorem pooled_invalid {domain : Nat → Prop} {s : Cpu} {r w : Registers} {m : RAM}
    {base wire fuel callback user : Nat} {e : PooledEntry.Input} {ticks : UInt32}
    (hit : Link.AtPC text domain s fuel (inputBase+105) w m)
    (frame : Input.PooledStack domain base r m) (fixed : Input.Fixed base (args r) w)
    (physical : w 29 = e.physical) (decoded : e.decoded.length ≤ 4000000)
    (annex : e.annex.all (fun a => a.head? == some 0x50) = true)
    (auth : Input.AuthInput domain base (Input.declaredRegs w) m callback user wire
      e.decoded.length ticks)
    (control : Input.AuthSpan domain base (w 5) (w 14) e.control m)
    (invalid : e.admissible ticks = false) (services : PooledEntry.Services) :
    PooledAnswer domain s r (PooledEntry.verifyInput e ticks services) := by
  have none : PooledEntry.verifyInput e ticks services = none := by
    simp [PooledEntry.verifyInput, invalid, guard]
  rw [none]
  apply denied
  by_cases shape : w 14 ≤ 4097 ∧ w 14 % 32 = 1
  · have present : 0 < e.control.length := by have := control.length; omega
    have first := List.getElem?_eq_getElem present
    have tag : readLE m 1 (w 5) = e.control[0].toNat := control.bytes 0 _ first
    have access : Mapped domain 1 (w 5) := by
      have := control.length
      exact fun k lo hi => control.mapped k lo (by omega)
    by_cases declared : readLE m 1 (w 5) = 0xdb
    · obtain ⟨next, live⟩ := input_auth_leaf.run verifier_image hit fixed
        shape.1 shape.2 access declared
      apply frame.limit next live auth
      rintro ⟨cap, ratio⟩
      have len : e.control.length ≤ 4097 := control.length ▸ shape.1
      have size : e.control.length % 32 = 1 := control.length ▸ shape.2
      have head : e.control.head? = some 0xdb := by
        have byte : e.control[0] = 0xdb := UInt8.toNat_inj.mp (tag.symm.trans declared)
        rw [List.head?_eq_getElem?]
        exact first.trans (congrArg some byte)
      have small : e.physical ≤ 4000000 := by rw [← physical]; exact auth.physical
      change e.decoded.length ≤ 16 * w 29 at ratio
      rw [physical] at ratio
      have allowed : e.admissible ticks = true := by
        simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨⟨⟨small, decoded⟩, annex⟩, len⟩, size⟩, head⟩, cap⟩, ratio⟩
      exact Bool.false_ne_true (invalid.symm.trans allowed)
    exact frame.badControl hit fixed (.inr ⟨access, declared⟩)
  exact frame.badControl hit fixed (.inl shape)

open Verifier.Pooled in
/-- Agreement from rs_verify_pooled. For a malformed witness the
    result holds independently of host services. For a valid witness,
    the callback observes the three selected spans and both replies
    are related to the release interpreter under its storage contracts. -/
def PooledPublic (ports : Option ServicePCs) (domain : Nat → Prop) (s : Cpu) (r : Registers) (m : RAM)
    (base slots width : Nat) (refs : Input.Pointers)
    (e : PooledEntry.Input) (ticks : UInt32)
    (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) :=
  Mapped domain 4 (r 15) ∧ (r 16 ≠ 0 → Mapped domain 20 (r 16)) ∧
  if e.admissible ticks then
    ∃ w a, Input.FrameWrites base a (initialized m r) ∧ Input.workspaceOK a (r 10) = true ∧
      CallbackData domain base refs.wire w a e ∧
      Input.ThroughAuth text domain s a w inputBase refs.callback refs.user refs.wire
        e.decoded.length (fun ok back => Link.ThroughFills text domain (fun cpu =>
          PooledProgram ports refs.user domain cpu r a base (r 10) slots width refs.wire
            refs.stream e ticks ok ctx host) back)
  else ∀ services, PooledAnswer domain s r (PooledEntry.verifyInput e ticks services)

open Verifier.Pooled in
/-- Memory and host contracts at the public pooled entry. An input that
    fails initial admission needs neither a resident layout nor a service table. -/
structure PooledABI (ports : Option ServicePCs) (domain : Nat → Prop) (s : Cpu)
    (r : Registers) (m : RAM) (base slots width : Nat) (refs : Input.Pointers)
    (e : PooledEntry.Input) (ticks : UInt32) (ctx : Extensions.TxGet.Context)
    (host : ReleaseMachine.Host) : Prop where
  ready : Ready s r (ptr 5)
  ram : Covers s m domain
  bounds : Input.PooledBounds domain base r
  input : Input.Witness domain base r m refs e.stream.length e.decoded.length
      e.control e.annex ticks
  sent : r 14 = e.transmittedLength
  mapped : r 16 ≠ 0 → Mapped domain 20 (r 16)
  outside : Libc.External refs.callback
  prog : Input.OutsideOutput r refs.wire e.decoded.length
  tracker : Input.OutsideOutput r (r 11+72) 8
  rom : Input.OutsideOutput r dataAddress rodata.length
  work : Input.OutsideOutput r (r 10) (workspaceSize slots width)
  space : e.admissible ticks = true →
      Input.Layout domain base (r 11) (r 10) refs.wire slots width e.decoded dataAddress rodata m
  streamMemory : e.admissible ticks = true →
      StreamPayload domain m refs.stream e.stream ∧ refs.stream + e.stream.length < 2^64 ∧
      (e.stream.length ≠ 0 → Input.OutsideInput base refs.stream e.stream.length ∧
        Input.OutsideOutput r refs.stream e.stream.length ∧
        AwayFromWorkspace (r 10) slots width refs.stream e.stream.length)
  below : e.admissible ticks = true → 0x1cbb0 ≤ base - 22576 - execStackDepth
  callbacks : e.admissible ticks = true → Compute.entry e.decoded.length ≤ ticks.toNat →
      ∀ pc, ports = some pc →
        Input.ServiceInput domain base (r 10) slots width (r 11) m (pc.bindHost ctx refs.user host) pc.valueAt ∧
        Input.OutsideOutput r (r 11) 88 ∧
        Input.TransactionOutside r (pc.bindHost ctx refs.user host) pc.valueAt

open Verifier.Pooled in
/-- Run the linked verifier from the public ABI. Size, annex, leaf,
    tick and expansion failures require no preflight or interpreter
    hypothesis. Only admissible inputs require the stream payload.
    For an empty payload the stream has no separation constraints. -/
theorem pooled_public {ports : Option ServicePCs} {domain : Nat → Prop} {s : Cpu} {r : Registers} {m : RAM}
    {base slots width : Nat} {refs : Input.Pointers} {e : PooledEntry.Input} {ticks : UInt32}
    {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
    (abi : PooledABI ports domain s r m base slots width refs e ticks ctx host)
    (supported : e.admissible ticks = true → Compute.entry e.decoded.length ≤ ticks.toNat →
      SupportedMain ports width e.decoded ticks) :
    PooledPublic ports domain s r m base slots width refs e ticks ctx host := by
  obtain ⟨ready, ram, bounds, input, sent, mapped, outside, prog, tracker, rom, work, space,
    streamMemory, below, callbacks⟩ := abi
  have price : Input.physical e.stream.length (r 14) e.control.length e.annex = e.physical := by
    rw [sent]
    rfl
  refine ⟨input.pool, mapped, ?_⟩
  by_cases sizes : 1 + Input.itemSize e.stream.length ≤ 4000000 ∧
      e.decoded.length ≤ 4000000 ∧ r 14 ≤ 4000000
  case neg =>
    have rejected := bounds.badSizes ready ram input sizes
    have invalid : e.admissible ticks = false := by
      apply Bool.eq_false_iff.mpr
      intro valid
      simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨⟨⟨⟨⟨⟨small, decoded⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := valid
      change e.physical ≤ 4000000 at small
      rw [← price, Input.physical] at small
      have := Input.itemSize.bounds (r 14)
      exact sizes ⟨by omega, decoded, by omega⟩
    rw [if_neg (by simp [invalid])]
    intro services
    simp only [PooledEntry.verifyInput, invalid, guard, Bool.false_eq_true, ↓reduceIte]
    exact denied rejected
  obtain ⟨streamFits, decoded, transmitted⟩ := sizes
  have run := bounds.witness ready ram input streamFits decoded transmitted
  dsimp only at run
  rw [price] at run
  split at run
  · rename_i checked
    obtain ⟨w, a, same, site⟩ := run
    obtain ⟨_, hit⟩ := site.hit
    have data := input.keep bounds.top same
    have auth := data.auth site bounds.call.provided checked.1
    have control : Input.AuthSpan domain base (w 5) (w 14) e.control a := by
      rw [site.control, site.size]
      exact data.leaf
    split
    · rename_i valid
      have stack := data.balanceSafe.stack
      obtain ⟨payload, streamRoom, separated⟩ := streamMemory valid
      have stable (live : e.stream.length ≠ 0) : Input.StableInput r base refs.stream e.stream.length := by
        obtain ⟨outsideInput, output, workspace⟩ := separated live
        have := (space valid).headerSize
        unfold Input.OutsideInput at outsideInput
        unfold AwayFromWorkspace at workspace
        exact ⟨by omega, output, by omega⟩
      have stream : Input.StreamSource domain base a (w 12) refs.stream e.stream := by
        rw [site.items]
        exact input.streamSource payload stable bounds.top same
      have annex : Input.AuthSpan domain base (w 7) (w 6) (e.annex.getD []) a := by
        rw [site.annex, site.annexLen]
        exact data.payload
      have absent (none : e.annex = Option.none) : w 7 = 0 := by
        have extra := data.extra
        rw [none] at extra
        exact site.annex.trans extra.2
      have layout := (space valid).initialize bounds.top prog rom tracker work.cells.header
      have live := layout.keep same
      have current : Input.Layout domain base (r 11) (w 10) refs.wire slots width e.decoded
          dataAddress rodata a := by rw [site.workspace]; exact live
      have installed (enough : Compute.entry e.decoded.length ≤ ticks.toNat)
          (pc : ServicePCs) (on : ports = some pc) :
          Input.ServiceInput domain base (w 10) slots width (r 11) a
            (pc.bindHost ctx refs.user host) pc.valueAt := by
        rw [site.workspace]
        obtain ⟨table, away, stable⟩ := callbacks valid enough pc on
        exact (table.initialize bounds.top away stable).keep same
      obtain ⟨_, _, spans, called⟩ := pooled_control ctx host hit site.frame site.fixed valid
        site.sum auth outside.afterText site.output site.pool site.verifier (by omega) mapped stream streamRoom
        (fun live => (separated live).1)
        (fun live => by rw [site.workspace]; exact (separated live).2.2)
        control annex absent current (by rw [site.workspace]; exact work) (below valid) installed (supported valid)
      have changed : Input.FrameWrites base (Input.authRAM a base w) (initialized m r) :=
        Input.AuthWrites.frame Input.authRAM.keep |>.trans same
      have clear := (layout.status changed).trans (Input.initialized_ok m input.workspace)
      rw [site.workspace] at called
      exact ⟨w, _, changed, clear, spans, called⟩
    rename_i invalid
    exact pooled_invalid hit site.frame site.fixed site.sum decoded checked.2 auth control
      (Bool.eq_false_iff.mpr invalid)
  rename_i failed
  have invalid : e.admissible ticks = false := by
    apply Bool.eq_false_iff.mpr
    intro valid
    simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨small, _⟩, tag⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := valid
    exact failed ⟨small, tag⟩
  rw [if_neg (by simp [invalid])]
  intro services
  simp only [PooledEntry.verifyInput, invalid, guard, Bool.false_eq_true, ↓reduceIte]
  exact denied run

private theorem PooledExecution.delivers {ports : Option ServicePCs} {domain : Nat → Prop} {s : Cpu}
    {r w : Registers} {m : RAM} {base p slots width wire callback owner src len : Nat}
    {program : List UInt8} {entry : PooledEntry.Receipt} {answer : Option PooledEntry.Receipt}
    {ok : Bool} {svc : Option Link.Services} {goal : Cpu → Prop}
    (run : PooledExecution ports svc domain s r w m base p slots width src len program entry answer)
    (stack : w 2 = base) (machine : w 10 = base+80) (arg : w 11 = wire) (room : inputStackDepth ≤ base)
    (available : ∀ dir, preflightDecision program ⟨entry.spent, entry.remaining⟩ = .inr dir →
      ∀ zero, backing dir slots width = .allocate zero →
        Input.Storage domain r base p slots width wire program.length owner (storageBytes dir) ∧
        BorrowedInputs ports svc (r 11) src len (storageBytes dir) owner)
    (finish : ∀ cpu, PooledAnswer domain cpu r answer →
      Input.Delivers domain callback ok owner svc cpu goal) :
    Input.Delivers domain callback ok owner svc s goal := by
  apply Input.Delivers.fills run
  rintro cpu ⟨a, _, paths⟩
  cases scan : preflightDecision program ⟨entry.spent, entry.remaining⟩ with
  | inl verdict =>
    rw [scan] at paths
    exact finish cpu paths
  | inr dir =>
    rw [scan] at paths
    apply Input.Delivers.storage paths (available dir scan) stack machine arg room
    intro state addr valid done
    obtain ⟨_, _, z, hit, ptrArg, link, resume⟩ := done
    obtain ⟨back, t, ready, ram, abi, _⟩ := hit.hostReturn z (p := 0) (by decide)
    apply Input.Delivers.call hit (.free link (by rw [ptrArg]; exact valid)) ready ram abi
    rw [link] at ready
    exact finish back (resume back t z ready ram abi (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ _ _ _ => rfl))

/-- For either authentication result, exhibit a connected execution
    through all host returns. Only a reached allocation needs backing.
    This chooses successful storage and cleanup, with no external
    workspace provider. The universal proof also covers a null reply. -/
theorem PooledPublic.execute {ports : Option ServicePCs} {domain : Nat → Prop} {s : Cpu} {r : Registers} {m : RAM}
    {base slots width : Nat} {refs : Input.Pointers} {e : PooledEntry.Input} {ticks : UInt32}
    {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
    (run : PooledPublic ports domain s r m base slots width refs e ticks ctx host)
    (ok : Bool) (owner : Nat)
    (available : e.admissible ticks = true → ok = true →
      ∀ entry, PooledEntry.atEntry e.decoded.length ticks = some entry →
      ∀ dir, preflightDecision e.decoded ⟨entry.spent, entry.remaining⟩ = .inr dir →
      ∀ zero, backing dir slots width = .allocate zero →
        Input.Storage domain r base (r 10) slots width refs.wire e.decoded.length owner
          (storageBytes dir) ∧ BorrowedInputs ports (serviceCalls ports refs.user ctx host) (r 11)
            refs.stream e.stream.length (storageBytes dir) owner) :
    let svc := ReleaseInterpreter.bodyServices (Extensions.run ctx) host (fun _ _ _ => ok) true
    let expected := PooledEntry.pooled e ticks svc
    ∃ t regs a, Input.Execution domain refs.callback ok owner (serviceCalls ports refs.user ctx host) s t ∧
      Ready t regs (BitVec.ofNat 64 (r 1)) ∧ Preserved r regs ∧
      regs 10 = expected.ok.toNat ∧ Covers t a domain ∧
      readLE a 4 (r 15) = expected.balance.toNat ∧
      (r 16 ≠ 0 → readReceipt a (r 16) = expected.result) := by
  let svc := ReleaseInterpreter.bodyServices (Extensions.run ctx) host (fun _ _ _ => ok) true
  let expected := PooledEntry.pooled e ticks svc
  let goal := fun t => ∃ regs a, Ready t regs (BitVec.ofNat 64 (r 1)) ∧ Preserved r regs ∧
    regs 10 = expected.ok.toNat ∧ Covers t a domain ∧ readLE a 4 (r 15) = expected.balance.toNat ∧
      (r 16 ≠ 0 → readReceipt a (r 16) = expected.result)
  have finish (cpu : Cpu) (out : PooledAnswer domain cpu r (PooledEntry.verifyInput e ticks svc)) :
      Input.Delivers domain refs.callback ok owner (serviceCalls ports refs.user ctx host) cpu goal := by
    obtain ⟨_, t, regs, a, steps, data⟩ := out.observation
    exact ⟨t, .done (Libc.lift steps), regs, a, data⟩
  suffices Input.Delivers domain refs.callback ok owner (serviceCalls ports refs.user ctx host) s goal by
    obtain ⟨t, steps, regs, a, data⟩ := this
    exact ⟨t, regs, a, steps, data⟩
  obtain ⟨_, _, gate⟩ := run
  split at gate
  case isFalse => exact finish s (gate svc)
  rename_i valid
  obtain ⟨_, _, _, clear, _, request⟩ := gate
  apply Input.Delivers.auth request
  intro back fills
  apply Input.Delivers.fills fills
  intro cpu body
  unfold PooledProgram at body
  rw [clear] at body
  split at body
  · exact finish cpu body
  rename_i entry paid
  split at paid
  case isFalse => contradiction
  rename_i approved
  obtain ⟨w, a, start, _, steps, _, _, stack, machine, arg, room, execute⟩ := body
  obtain ⟨t, tail, data⟩ := execute.delivers stack machine arg room
    (available valid approved entry paid) finish
  exact ⟨t, tail.prepend (Libc.lift steps), data⟩

/-! Connect the pooled entry to the original witness. The host supplies
  the authenticated envelope, decoded program and execution-read check.
  The linked verifier accounts for the original item length. -/
namespace Transport

open CSource

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def permitted (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (schedule : Option ByteArray) (input : PooledEntry.Input) (entry : PooledEntry.Receipt) : Bool :=
  match schedule with
  | none => true
  | some tape =>
    (ExecutionReads.activeBody ctx host input.decoded input.stream entry.remaining.toNat
      (ExecutionReads.byteReader tape input.decoded.length) 0).isSome

private theorem permitted_eq (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (schedule : Option ByteArray) (input : PooledEntry.Input) (entry : PooledEntry.Receipt) :
    (bif permitted ctx host schedule input entry then
      (Extensions.run ctx host input.decoded input.stream entry.remaining.toNat).map
        (ReleaseInterpreter.bodyReceipt entry)
     else none) =
    (ExecutionReads.activeRun ctx schedule host input.decoded input.stream entry.remaining.toNat).map
      (ReleaseInterpreter.bodyReceipt entry) := by
  cases schedule with
  | none => rfl
  | some tape =>
    simp only [permitted, ExecutionReads.activeRun, ← Zstd.PageRead.span.eq_def,
      ExecutionReads.span_reader]
    cases run : ExecutionReads.activeBody ctx host input.decoded input.stream entry.remaining.toNat
      (ExecutionReads.byteReader tape input.decoded.length) 0 with
    | none => rfl
    | some pair =>
      obtain ⟨s, _⟩ := pair
      rw [(ExecutionReads.activeBody_projects ctx host input.decoded input.stream
        entry.remaining.toNat).accept run]
      rfl

/-- The reply at the ABI callback after transport authentication. An unfunded
    entry is rejected by the verifier itself. Plain and resident programs have
    no schedule, so every funded entry on those paths gets a positive reply. -/
def reply (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (schedule : Option ByteArray)
    (e : PooledEntry.Input) (ticks : UInt32) :=
  match PooledEntry.atEntry e.decoded.length ticks with
  | none => true
  | some entry => permitted ctx host schedule e entry

theorem reply_none (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (e : PooledEntry.Input) (ticks : UInt32) :
    reply ctx host none e ticks = true := by
  unfold reply
  split <;> rfl

/-- The P2 check replays the modeled body. A failed read or a failed body
    can reject at the callback. Either way the public receipt agrees. -/
theorem pooled (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (schedule : Option ByteArray)
    (e : PooledEntry.Input) (ticks : UInt32) :
    PooledEntry.pooled e ticks (ReleaseInterpreter.bodyServices (Extensions.run ctx) host
      (fun _ _ _ => reply ctx host schedule e ticks) true) =
    PooledEntry.pooled e ticks (ReleaseInterpreter.bodyServices (ExecutionReads.activeRun ctx schedule)
      host (fun _ _ _ => true) true) := by
  unfold PooledEntry.pooled
  suffices PooledEntry.verifyInput e ticks
      (ReleaseInterpreter.bodyServices (Extensions.run ctx) host
        (fun _ _ _ => reply ctx host schedule e ticks) true) =
      PooledEntry.verifyInput e ticks
        (ReleaseInterpreter.bodyServices (ExecutionReads.activeRun ctx schedule)
          host (fun _ _ _ => true) true) by rw [this]
  cases check : e.admissible ticks with
  | false => simp [PooledEntry.verifyInput, check, guard, failure]
  | true =>
    cases paid : PooledEntry.atEntry e.decoded.length ticks with
    | none => simp [PooledEntry.verifyInput, check, guard, reply, paid, ReleaseInterpreter.bodyServices]
    | some entry =>
      have fields := permitted_eq ctx host schedule e entry
      cases allow : permitted ctx host schedule e entry <;>
        simp [PooledEntry.verifyInput, check, guard, failure, reply, paid,
          ReleaseInterpreter.bodyServices, allow] at fields ⊢ <;> rw [fields]

def host (tx : Host.Tx) (idx : UInt32) (spent : Host.Input) (resolved : ReleaseTransport.Input) :
    ReleaseMachine.Host :=
  let ctx := ReleaseHost.context tx idx spent resolved.envelope
  { context := ctx, program := resolved.envelope.program,
    schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg) }

/-- The selected program, stream and annex come from the authenticated
    envelope. Only the second item's physical length is taken from the wire. -/
def input (resolved : ReleaseTransport.Input) (item path : Bytes) : PooledEntry.Input :=
  ⟨resolved.envelope.stream, resolved.envelope.program, item.length, 0xdb :: path,
    resolved.envelope.annex⟩

def wire (resolved : ReleaseTransport.Input) (item path : Bytes) :=
  [resolved.envelope.stream, item, 0xdb :: path] ++ resolved.envelope.annex.toList

private theorem compact (n : Nat) (fits : n ≤ 4000000) :
    Input.itemSize n = (Host.compact n).length + n := by
  unfold Input.itemSize Host.compact
  (repeat' split) <;> simp only [Host.le, List.length_cons, List.length_map,
    List.length_range] <;> omega

private theorem physical (stream item control : Bytes) (annex : Option Bytes)
    (bounded : Host.witnessSize ([stream,item,control] ++ annex.toList) ≤ 4000000) :
    Input.physical stream.length item.length control.length annex =
      Host.witnessSize ([stream,item,control] ++ annex.toList) := by
  cases annex with
  | none =>
    change 1 + Input.itemSize stream.length + Input.itemSize item.length +
      Input.itemSize control.length + 0 = Host.witnessSize [stream,item,control]
    change Host.witnessSize [stream,item,control] ≤ 4000000 at bounded
    simp only [Host.witnessSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    rw [compact stream.length (by omega), compact item.length (by omega),
      compact control.length (by omega), show (Host.compact [stream,item,control].length).length = 1 from rfl]
    omega
  | some a =>
    change 1 + Input.itemSize stream.length + Input.itemSize item.length +
      Input.itemSize control.length + Input.itemSize a.length =
        Host.witnessSize [stream,item,control,a]
    change Host.witnessSize [stream,item,control,a] ≤ 4000000 at bounded
    simp only [Host.witnessSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    rw [compact stream.length (by omega), compact item.length (by omega),
      compact control.length (by omega), compact a.length (by omega),
      show (Host.compact [stream,item,control,a].length).length = 1 from rfl]
    omega

/-- Transport authentication discharges all the pooled witness checks.
    The caller's balance is the only remaining input to admissibility. -/
theorem admitted {spent : Host.Input} {resolved : ReleaseTransport.Input} {witness : List Bytes}
    (accepted : ReleaseTransport.authenticate ZstdTransport.decode spent.spent witness = some resolved) :
    ∃ item path, witness = wire resolved item path ∧
      (input resolved item path).physical = resolved.envelope.physical ∧
      ∀ ticks, (input resolved item path).admissible ticks = true ↔ ticks.toNat ≤ 16000000 := by
  obtain ⟨item,path,shape,annex,aligned,bound,size,small,cap,_,_,_,choice⟩ :=
    ReleaseTransport.authenticate_valid accepted
  change resolved.envelope.physical ≤ 4000000 at cap
  let e := input resolved item path
  have count : e.physical = resolved.envelope.physical := by
    rw [size,shape]
    exact physical resolved.envelope.stream item (0xdb :: path) resolved.envelope.annex
      (by rw [← shape, ← size]; exact cap)
  have decoded : e.decoded.length ≤ 4000000 ∧ e.decoded.length ≤ 16 * e.physical := by
    change resolved.envelope.program.length ≤ 4000000 ∧
      resolved.envelope.program.length ≤ 16 * e.physical
    rw [count]
    rcases choice with ⟨raw,_⟩ | ⟨_,result⟩
    · rw [raw]; omega
    rw [ZstdTransport.decode_eq] at result
    obtain ⟨_,limit,ratio,_⟩ := ZstdTransport.spec_bounds result
    exact ⟨limit,ratio⟩
  have opt : e.annex.all (fun a => a.head? == some 0x50) = true := by
    change resolved.envelope.annex.all _ = true
    cases h : resolved.envelope.annex with
    | none => rfl
    | some a =>
      have start := annex a (by simp [h])
      simp [start]
  refine ⟨item,path,shape,count,?_⟩
  intro ticks
  simp only [PooledEntry.Input.admissible, Bool.and_eq_true, decide_eq_true_eq]
  have sizeOK : e.physical ≤ 4000000 := count ▸ cap
  have n : e.control.length = path.length + 1 := rfl
  constructor
  · exact fun h => h.1.2
  intro balance
  exact ⟨⟨⟨⟨⟨⟨⟨sizeOK,decoded.1⟩,opt⟩,show e.control.length ≤ 4097 by omega⟩,
    show (e.control.length % 32 == 1) = true from beq_iff_eq.mpr (by omega)⟩,rfl⟩,balance⟩,decoded.2⟩


theorem verify {tx : Host.Tx} {idx : UInt32} {resolved : ReleaseTransport.Input}
    {item path : Bytes} (paths : ReleaseHost.Paths tx) (ticks : UInt32)
    (inside : idx.toNat < tx.inputs.length)
    (accepted : ReleaseTransport.authenticate ZstdTransport.decode tx.inputs[idx.toNat].spent
      (wire resolved item path) = some resolved) :
    let witness := wire resolved item path
    let ctx : Extensions.TxGet.Context := ⟨tx, ⟨idx.toNat, inside⟩, witness[3]?.isSome, paths⟩
    let h := host tx idx tx.inputs[idx.toNat] resolved
    let e := input resolved item path
    Scheduled.active tx idx witness paths ticks =
      PooledEntry.pooled e ticks (ReleaseInterpreter.bodyServices (Extensions.run ctx) h
        (fun _ _ _ => reply ctx h resolved.schedule e ticks) true) := by
  dsimp only
  rw [pooled]
  unfold Scheduled.active ReleaseHost.withInput
  rw [dif_pos inside]
  simp only [Scheduled.present, List.getElem?_eq_getElem inside, accepted, bind, Option.bind_some]
  unfold wire input
  cases resolved.envelope.annex <;> rfl

end Transport

/-- For every serialized witness, either selection fails on the host or
    the selected input admits a Sail execution returning the scheduled
    result. The caller supplies memory, service entry points and any
    backing storage actually requested by the linked verifier. -/
def ScheduledExecution (decoder : ZstdTransport.Decoder) (tx : Host.Tx) (idx : UInt32)
    (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32)
    (expected : PooledEntry.Observation) : Prop :=
    if inside : idx.toNat < tx.inputs.length then
      let spent := tx.inputs[idx.toNat]
      let ctx : Extensions.TxGet.Context := ⟨tx, ⟨idx.toNat,inside⟩, witness[3]?.isSome, paths⟩
      match ReleaseTransport.authenticate decoder spent.spent witness with
      | none => expected = CSource.ReleasePublic.zero
      | some resolved =>
        ∃ item path, witness = Transport.wire resolved item path ∧
          let e := Transport.input resolved item path
          let host := Transport.host tx idx spent resolved
          let ok := Transport.reply ctx host resolved.schedule e ticks
          e.physical = resolved.envelope.physical ∧
          (e.admissible ticks = true ↔ ticks.toNat ≤ 16000000) ∧
          ∀ {pc : ServicePCs} {domain : Nat → Prop} {s : Cpu} {r : Registers} {m : RAM}
            {base slots : Nat} {refs : Input.Pointers},
          PooledABI (some pc) domain s r m base slots 520 refs e ticks ctx host →
          ∀ owner : Nat,
          (e.admissible ticks = true → ok = true →
            ∀ entry, PooledEntry.atEntry e.decoded.length ticks = some entry →
            ∀ dir, preflightDecision e.decoded ⟨entry.spent, entry.remaining⟩ = .inr dir →
            ∀ zero, backing dir slots 520 = .allocate zero →
              Input.Storage domain r base (r 10) slots 520 refs.wire e.decoded.length owner
                (storageBytes dir) ∧
              BorrowedInputs (some pc) (serviceCalls (some pc) refs.user ctx host) (r 11)
                refs.stream e.stream.length (storageBytes dir) owner) →
          ∃ t regs a,
            Input.Execution domain refs.callback ok owner (serviceCalls (some pc) refs.user ctx host) s t ∧
            Ready t regs (BitVec.ofNat 64 (r 1)) ∧ Preserved r regs ∧
            regs 10 = expected.ok.toNat ∧ Covers t a domain ∧
            readLE a 4 (r 15) = expected.balance.toNat ∧
            (r 16 ≠ 0 → readReceipt a (r 16) = expected.result)
    else expected = CSource.ReleasePublic.zero

theorem scheduled_public (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    ScheduledExecution ZstdTransport.decode tx idx witness paths ticks
      (Scheduled.active tx idx witness paths ticks) := by
  unfold ScheduledExecution
  split
  · rename_i inside
    dsimp only
    cases selected : ReleaseTransport.authenticate ZstdTransport.decode tx.inputs[idx.toNat].spent witness with
    | none =>
      simp [Scheduled.active, ReleaseHost.withInput, inside, Scheduled.present, selected]
    | some resolved =>
      dsimp only
      obtain ⟨item, path, rfl, size, valid⟩ := Transport.admitted selected
      refine ⟨item, path, rfl, size, valid ticks, ?_⟩
      intro pc domain s r m base slots refs abi owner available
      rw [Transport.verify paths ticks inside selected]
      exact (pooled_public abi (fun _ _ => SupportedMain.ofServices)).execute _ owner available
  rename_i outside
  simp [Scheduled.active, ReleaseHost.withInput, outside]

/-- Use the modeled C decoder entries, with arbitrary initial slot
    contents, and compare with the source-level receipt. Only the
    verifier runs as linked Sail instructions in this theorem. -/
theorem scheduled_source (env : CSource.ReleaseVerifier.Environment)
    (available : env.workspace.available) (initial : FourHNative.Memory)
    (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    ScheduledExecution (ZstdTransport.native initial) tx idx witness paths ticks
      (CSource.Public.activeScheduled env initial tx idx witness paths ticks) := by
  rw [CSource.Public.active_scheduled env available, ZstdTransport.native_eq, ← ZstdTransport.decode_eq]
  exact scheduled_public tx idx witness paths ticks

end

#print axioms releaseConstant
#print axioms releaseNot
#print axioms releaseSize
#print axioms releasePair
#print axioms releaseBytes
#print axioms releaseArith
#print axioms releaseProduct
#print axioms releaseSlice
#print axioms releaseDigits
#print axioms releaseRead
#print axioms releaseArg
#print axioms releaseLoad
#print axioms releasePack
#print axioms releaseTimelock
#print axioms releaseCurve
#print axioms releaseSchnorr
#print axioms releaseServiceSteps
#print axioms releaseReduction
#print axioms releaseRecords
#print axioms releaseBank
#print axioms releaseVerifyEqual
#print axioms releaseJoinBits
#print axioms releaseChain
#print axioms releaseSighash
#print axioms releasePath
#print axioms release_receipt
#print axioms PooledAnswer.observation
#print axioms SupportedMain.ofBytes
#print axioms SupportedMain.ofServices
#print axioms pooled_after_deque
#print axioms pooled_source_return
#print axioms pooled_sources
#print axioms standalone_authenticate
#print axioms pooled_public
#print axioms PooledPublic.execute
#print axioms Transport.verify
#print axioms Transport.admitted
#print axioms scheduled_public
#print axioms scheduled_source
#print axioms pooled_invalid
#print axioms pooled_control
#print axioms pooled_program
#print axioms release_sources
#print axioms release_success_headers
#print axioms release_metered
#print axioms release_short_call
#print axioms release_first_literals
#print axioms release_literals
#print axioms deque_run
run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
