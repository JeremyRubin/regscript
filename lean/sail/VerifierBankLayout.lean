import VerifierPreflight
import VerifierPayment
import WalkExecLaunch
import WalkExecVisitRun
import WalkExecCallHeader
import WalkExecNullary
import WalkExecArgCall

/-! Linked header and bank setup in run_deque_program. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_end : WalkBatch.Preflight.BankEnd code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_implicit : WalkBatch.Preflight.ImplicitBank code routineScanSite :=
  ⟨by intro op w; rfl⟩

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem implicit_preflight {domain : Nat → Prop} {v w caller : Registers} {s : Cpu}
    {m : RAM} {origin fuel workspace pc : Nat} {program : List UInt8}
    {xs : ReleaseDirectory.Wire} {hdr : Compute.Header}
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (hit : Link.AtPC text domain s fuel (routineScanSite-164) w m)
    (pointer : Cell domain v m 8 (v 10) workspace) (room : workspace+2046 < 2^64)
    (data : BankState domain v m program origin dataAddress rodata hdr.routines)
    (cursors : readLE m 4 (v 2+9736) = 0) (lenReg : w 9 = program.length)
    (count : w 18 = hdr.routines) (small : hdr.routines ≤ 255)
    (input : FieldReader v m origin program.length xs)
    (frame : DequeFrame domain v w caller pc m)
    (read : Compute.readHeader (program.map UInt8.toFin) = some (hdr,xs)) (zero : hdr.banks = 0)
    (high : v 2+22576 ≤ v 10) (clear : readLE m 1 (v 2+9720) = 0) :
    Outcome text domain s v caller pc m routineScanSite program origin dataAddress rodata
      (programDecision program) :=
  layout_implicit.outcome layout_end directory_code args bounds hit pointer room data
    cursors lenReg count small input frame read zero high clear

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_calls : WalkBatch.Preflight.LayoutCalls code routineScanSite 3228 3216 := by
  constructor
  · intro p op w; cases p <;> rfl
  · intro p; cases p <;> decide +kernel
  · intro p w; cases p <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem header_declaration : WalkBatch.Preflight.DeclarationCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem header_counts : WalkBatch.Preflight.HeaderCountCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_header : WalkBatch.Preflight.HeaderCode text routineScanSite :=
  ⟨verifier_image, ⟨_, _, layout_calls, uleb_leaf, byte_leaf⟩, header_declaration, header_counts⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_debit : WalkBatch.Preflight.HeaderDebit code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem header_preflight {domain : Nat → Prop} {v w caller : Registers} {s : Cpu}
    {m : RAM} {origin fuel workspace pc : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin program.length)
    (input : FieldReader v m origin program.length (program.map UInt8.toFin))
    (hit : Link.AtPC text domain s fuel (routineScanSite-329) w m)
    (data : HeaderMemory domain v m program origin dataAddress rodata work workspace)
    (frame : DequeFrame domain v w caller pc m) (lenReg : w 9 = program.length)
    (zero : ∀ hdr xs next, admitHeader program work = some (hdr,xs,next) → hdr.banks = 0) :
    Outcome text domain s v caller pc (preflightRAM v m program work) routineScanSite
      program origin dataAddress rodata (preflightDecision program work) :=
  layout_header.implicit layout_debit layout_implicit layout_end directory_code args bounds
    input hit data frame lenReg zero

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_setup : WalkBatch.Preflight.BankSetup code routineScanSite :=
  ⟨by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_test : WalkBatch.Preflight.BankTest code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_placement : WalkBatch.Preflight.BankPlacement code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem layout_code : WalkBatch.Preflight.LayoutCode text routineScanSite dataAddress rodata :=
  ⟨directory_code, layout_header, layout_debit, layout_implicit, layout_setup, layout_test,
    layout_placement, layout_end⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_start : WalkBatch.Preflight.DequeStart code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · rfl
  · intro op w; rfl

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_preflight {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace) :
    LayoutResult text domain s (dequeView caller) caller pc
      (dequeInstalled (dequeView caller) caller m) routineScanSite
      program (caller 11) dataAddress rodata work :=
  deque_start.preflight layout_code entry ram input

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem arena_start : WalkBatch.Preflight.ArenaStart code routineScanSite := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem arena_choice : WalkBatch.Preflight.ArenaChoice code routineScanSite := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_arena {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width) :
    Link.ThroughFills text domain (fun back =>
      ArenaOutcome text domain back (dequeView caller) caller pc m routineScanSite
        program dataAddress rodata workspace slots width work) s :=
  deque_start.arena layout_code arena_start arena_choice entry ram input space data

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_allocate {domain : Nat → Prop} {v w caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8}
    {dir : ReleaseControl.Directory} {zero : Bool}
    (live : AtArena text domain s v w caller pc m routineScanSite program dataAddress rodata
      workspace slots width dir)
    (space : ArenaSpace domain v workspace slots width)
    (request : backing dir slots width = .allocate zero) :
    ThroughAllocation text domain s (clearLengths m workspace) routineScanSite (storageBytes dir) zero
      (AllocationResult text domain v caller pc (clearLengths m workspace)
        routineScanSite workspace dir.cursorBanks.length) :=
  live.allocated arena_choice deque_exit verifier_image space request

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem arena_cursor : WalkBatch.Preflight.CursorCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_entry : WalkBatch.Preflight.ExecEntry code routineScanSite walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_code : WalkBatch.Preflight.ExecCode text routineScanSite walkStart :=
  ⟨verifier_image, deque_exit, arena_choice, arena_cursor, exec_entry⟩

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_main {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8} {work : CSource.Charge.Work}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width) :
    Link.ThroughFills text domain (fun back =>
      MainEntry text domain back (dequeView caller) caller pc m routineScanSite walkStart
        program dataAddress rodata workspace slots width work) s :=
  deque_start.main layout_code arena_start exec_code entry ram input space data

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_exit : WalkBatch.Preflight.ExecExit code routineScanSite := by
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_finish : WalkBatch.Preflight.ExecFinish text routineScanSite walkStart :=
  ⟨verifier_image, walk_entry, walk_pop, walk_end, exec_exit, deque_exit⟩

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_empty {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (decision : preflightDecision program work = .inr dir) (empty : dir.main = [])
    (stream : StreamCounters (dequeView caller) m length pos) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites (dequeView caller) a (arenaReference (dequeView caller) caller m program work) ∧
        FinishedPaths text domain back (dequeView caller) caller pc a routineScanSite workspace
          slots width dir (fun p => OutsideDeque (dequeView caller) p (storageBytes dir))
          (decide (pos = length))) s :=
  (deque_main entry ram input space data).map
    (fun _ run => run.empty exec_finish input space decision empty stream)

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_checked {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width length pos : Nat} {program stream : List UInt8}
    {work : CSource.Charge.Work}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (closed : ∀ dir, preflightDecision program work = .inr dir → dir.main = [])
    (counters : StreamCounters (dequeView caller) m length pos) (remaining : length = pos + stream.length)
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (host : ReleaseMachine.Host) :
    Link.ThroughFills text domain (fun back =>
      ClosedResult text domain back (dequeView caller) caller pc m routineScanSite workspace
        slots width program work (ReleaseInterpreter.runWithEffects services ReleaseControl.frame
          host program stream work.remaining.toNat).isSome) s :=
  (deque_main entry ram input space data).map
    (fun _ run => run.compare exec_finish input space closed counters remaining services host)

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_no_work {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (separate : AwayFromWorkspace workspace slots width (caller 11) program.length)
    (decision : preflightDecision program work = .inr dir) (nonempty : dir.main ≠ [])
    (cost : ReleaseDirectory.parse program = some (dir, work.remaining.toNat))
    (services : ReleaseMachine.Host → ReleaseControl.Effects ReleaseMachine.State)
    (debit : ∀ h (s : ReleaseMachine.State), s.remaining = 0 → (services h).debit 1 s = none)
    (host : ReleaseMachine.Host) (stream : List UInt8) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites (dequeView caller) a (arenaReference (dequeView caller) caller m program work) ∧
        FinishedPaths text domain back (dequeView caller) caller pc a routineScanSite workspace
          slots width dir
          (fun p => FreshProgram (dequeView caller) p (storageBytes dir) (caller 11) program.length)
          (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
            work.remaining.toNat).isSome) s :=
  (deque_main entry ram input space data).map
    (fun _ run => run.noWork exec_finish walk_debit input space separate decision nonempty cost
      services debit host stream)

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_dispatch {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    {b : UInt8} {bs : List UInt8} {cost : Nat} {calls : UInt32}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir) (head : dir.main = b::bs)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (funded : cost < work.remaining.toNat)
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites (dequeView caller) a (arenaReference (dequeView caller) caller m program work) ∧
        RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir =
          some (ReleaseControl.Definitions.ready defs) → Recorded (dequeView caller) 0 a defs) ∧
        DispatchPaths text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width dir program.length dataAddress rodata.length b bs
          (WalkBatch.bodyCost work cost) calls) s :=
  (deque_main entry ram input space data).map
    (fun _ run => run.funded walk_headers input space apart decision head parsed funded initial)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_return : WalkBatch.Preflight.ReturnCode code routineScanSite := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_batch : WalkBatch.Preflight.BatchContinue code routineScanSite batchId := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_driver : WalkBatch.Preflight.DriverCode text routineScanSite walkStart batchId :=
  ⟨verifier_image, exec_entry, exec_return, exec_batch, batch_first, exec_exit, deque_exit⟩

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_resume {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {pc owner count : Nat} {program : List UInt8}
    {cur : Suspended} {fs : List Suspended}
    (out : AtStatus text domain s (dequeView caller) caller pc m routineScanSite owner 3)
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (state : DriverState domain (dequeView caller) m (caller 11) program count cur fs) :
    Driven text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      batchId (caller 11) program count (drive program count fs cur) :=
  out.run exec_driver entry state

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_launch {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width : Nat} {program : List UInt8}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory}
    {cost : Nat} {calls : UInt32}
    (entry : Ready s caller (ptr (routineScanSite-365))) (ram : Covers s m domain)
    (input : DequeInput domain (dequeView caller) caller pc m program dataAddress rodata
      work workspace)
    (space : ArenaSpace domain (dequeView caller) workspace slots width)
    (data : ArenaHeader m workspace slots width)
    (apart : WorkspaceSeparation workspace slots width (caller 11) program.length
      dataAddress rodata.length)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (initial : readLE m 4 (dequeView caller 10+24) = calls.toNat)
    (base : readLE m 8 (dequeView caller 10+80) = caller 11) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, LocalWrites (dequeView caller) a (arenaReference (dequeView caller) caller m program work) ∧
        RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        (∀ defs, ReleaseControl.definitionsUsing ReleaseControl.frame dir =
          some (ReleaseControl.Definitions.ready defs) → Recorded (dequeView caller) 0 a defs) ∧
        Launched text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width dir program dataAddress rodata
          (WalkBatch.bodyCost work cost) calls) s :=
  (deque_main entry ram input space data).map
    (fun _ run => run.launch input space apart decision parsed initial base)

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_visit {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {pc owner count first len : Nat} {program : List UInt8}
    {cur : Suspended} {fs : List Suspended} {work : CSource.Charge.Work} {calls : UInt32}
    {b : UInt8} {live peak : RoutineDepth.Frames}
    (out : VisitOutcome text domain s (dequeView caller) caller pc m routineScanSite owner
      batchId count (.routine b))
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (state : ExecutionState domain (dequeView caller) m (caller 11) program count dataAddress
      rodata work calls cur fs)
    (fields : Selection (dequeView caller) m b 0) (shared : SharedDepth (dequeView caller) m cur live)
    (target : Callee (dequeView caller) m (caller 11) program count b.toNat first len peak) :
    VisitedNullary text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      batchId (caller 11) program count cur fs work calls live peak first len :=
  out.nullary exec_driver batch_execute batch_invoke entry state fields shared target

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_call {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {pc owner count : Nat} {program : List UInt8}
    {cur : Suspended} {fs : List Suspended} {work : CSource.Charge.Work} {calls : UInt32}
    {b : UInt8} {bs : List UInt8} {live : RoutineDepth.Frames}
    (walk : AtWalk text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      program count dataAddress rodata work calls cur fs)
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (head : cur.rest program = b::bs) (kind : IsCall b)
    (shared : SharedDepth (dequeView caller) m cur live)
    (funded : work.remaining.toNat ≠ 0) :
    CallHeader text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      batchId program count dataAddress rodata work calls cur fs b bs live :=
  walk.readCall walk_headers walk_scan.toLayout exec_driver batch_push.toGuard batch_invoke
    entry head kind shared funded

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_nullary {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m z : RAM} {pc owner first cost : Nat} {program : List UInt8}
    {cur : Suspended} {fs : List Suspended} {work : CSource.Charge.Work} {calls : UInt32}
    {b id : UInt8} {bs wire : List UInt8} {live : RoutineDepth.Frames}
    {dir : ReleaseControl.Directory} {defs : List ReleaseControl.Routine}
    {defn : ReleaseControl.Routine}
    (walk : AtWalk text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      program dir.routines.length dataAddress rodata work calls cur fs)
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (head : cur.rest program = b::id::bs) (kind : IsCall b)
    (shared : SharedDepth (dequeView caller) m cur live)
    (funded : work.remaining.toNat ≠ 0)
    (data : RuntimeDirectory domain (dequeView caller) z program (caller 11) dataAddress rodata dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost))
    (recorded : Recorded (dequeView caller) 0 z defs)
    (table : TableIntact (dequeView caller) m z)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some 0)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn) :
    Nullary text domain s (dequeView caller) caller pc m routineScanSite walkStart owner batchId
      program dir.routines.length dataAddress rodata work calls cur fs live defn.peak b id bs
      first wire.length :=
  (deque_call walk entry head kind shared funded).nullary walk_scan.toLayout exec_driver
    batch_execute batch_invoke entry head data parsed recorded table inputs body summary
open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_literals {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m z : RAM} {pc owner first cost workspace width : Nat} {program : Bytes}
    {cur : Suspended} {fs : List Suspended} {work : CSource.Charge.Work} {calls : UInt32}
    {b id arity : UInt8} {bs wire rest banks : Bytes} {live : RoutineDepth.Frames}
    {dir : ReleaseControl.Directory} {defs : List ReleaseControl.Routine}
    {defn : ReleaseControl.Routine} {values : List Bytes}
    {st : ReleaseMachine.State} {effects : ReleaseBatch.Effects ReleaseMachine.State}
    (walk : AtWalk text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      program dir.routines.length dataAddress rodata work calls cur fs)
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (head : cur.rest program = b::id::bs) (kind : IsCall b)
    (shared : SharedDepth (dequeView caller) m cur live) (funded : work.remaining.toNat ≠ 0)
    (data : RuntimeDirectory domain (dequeView caller) z program (caller 11) dataAddress rodata dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) (recorded : Recorded (dequeView caller) 0 z defs)
    (table : TableIntact (dequeView caller) m z)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (space : ArgSpace domain (dequeView caller) workspace width (caller 11) program.length)
    (constants : ArgSpace domain (dequeView caller) workspace width dataAddress rodata.length)
    (regs : CallRegisters (dequeView caller) m workspace width st.registers)
    (balance : st.remaining = work.remaining.toNat)
    (clear : b = 0x5e → fs = [] → readLE m 2 (dequeView caller 2+10058) = 0)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    LiteralCall text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      batchId program dir.routines.length dataAddress rodata work calls cur fs live defn.peak
      b id bs first wire.length workspace width rest
      (loadArgs effects banks (values.map Arg.literal) 0 (recordState (dispatchState st) b)) :=
  walk.loadLiterals walk_headers walk_scan.toLayout exec_driver batch_push.toGuard batch_execute
    batch_invoke batch_writers batch_arguments entry head kind shared funded data parsed recorded
    table inputs body summary space constants regs balance clear read model positive limit capacity

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
