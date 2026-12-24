import Checked
import ReplayImage
import BatchExecute
import BatchInvokeRun
import BatchWriteFrame
import WalkExecArgStart
import WalkScan
import WalkLoopScan
import WalkLoopRun
import BaseScan
import WalkShared
import WalkReduction
import WalkEqualScan
import WalkHashScan
import WalkOperands
import WalkConstantScan
import PolicyScan
import WalkEffectScan
import WalkPolicyScan
import WalkLongScan
import WalkBankScan
import WalkIfScan
import WalkSpanReject
import WalkExecLaunch
import WalkExecVisitRun
import WalkExecCallHeader
import WalkExecNullary
import WalkExecArgPaths
import BatchCursor

/-! Replay the same ID dispatch contract at the locations selected
from this particular link, including the frame restoration. -/
namespace RegScript.RV64.SailProof

open CSource Replay

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Every checked pair has a Sail transition, including tail jumps.
This stops at the target, before the first callee instruction. -/
theorem replay_direct {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
    {t : Replay.Transfer} (member : t ∈ Replay.proposed)
    (entry : Ready s v (ptr t.pc)) (ram : Covers s m domain) :
    Link.AtPC Replay.text domain s 2 t.dest (t.after v) m := by
  have step : Link.Reaches domain (Replay.segment rv 2 t.pc v) m
      ⟨address t.dest, t.after v, m⟩ := by
    rw [Replay.direct member]
    exact ⟨trivial, rfl⟩
  exact replay_image.segment (by decide) entry ram step

theorem pop : Batch.Pop code site := by
  intro op r; rfl

theorem dispatch_id {domain : Nat → Prop} {s : Cpu} {v caller : Registers} {m : RAM}
    {memory : Bytes} {r : Reader} {pc p count : Nat} {more : Bool}
    (entry : Ready s v (ptr site.start)) (ram : Covers s m domain)
    (h : Batch.Input domain v m memory r p count more)
    (frame : Batch.Frame domain v caller m pc) :
    ∃ a, Batch.Outcome text domain s site v caller pc count a
        (Batch.onWire more count (r.unread memory)) ∧
      readLE a 8 (v 8+16) = r.pos + min 1 (r.unread memory).length ∧
      (r.unread memory = [] → a = m) ∧
      (∀ b, (r.unread memory).head? = some b → readLE a 1 (v 2+31) = b.toNat) ∧
      ∀ i, (i < v 8+16 ∨ v 8+24 ≤ i) → i ≠ v 2+31 → a i = m i :=
  Batch.dispatchId (l := site) ⟨replay_image, reader⟩ layout pop entry ram h frame

set_option maxHeartbeats 6000000 in
theorem push : Batch.Push code site := by
  constructor
  · constructor <;> intro op r <;> rfl
  · intro op r; rfl

theorem first_id : Batch.FromEntry text site :=
  Batch.firstId (l := site) ⟨replay_image, reader⟩ layout push pop

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_scan : Batch.Scan code site := by
  constructor <;> intro op r <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_debit : Batch.Debit code site := by
  constructor <;> intro op r <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_restore : Batch.Restore code site := by
  constructor <;> intro op r <;> rfl

theorem batch_execute : Batch.Execute code site :=
  ⟨layout, pop, batch_scan, batch_debit, batch_restore⟩

/-- The hint selects a candidate. Both the call instructions and the
reader body are separately checked at this address. -/
def callee (offset : Nat) : Nat :=
  ((Replay.proposed.find? fun t => t.pc == site.start+offset).map Transfer.dest).getD 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_words : Batch.Words code site (callee 44) := by
  constructor <;> constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

theorem batch_uleb : Link.Leaf text (callee 44) ulebBytes :=
  ⟨replay_image, by decide +kernel⟩

theorem batch_take : Link.Leaf text (callee 75) rsTakeBytes :=
  ⟨replay_image, by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_literal : Batch.Literal code site (callee 75) := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_cursor : Batch.Cursor code site (callee 58) := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_arguments : Batch.ArgumentCode text site (callee 44) (callee 75) := by
  refine ⟨layout, pop, batch_words, batch_uleb, batch_literal, batch_take, ?_, ⟨_, batch_cursor⟩⟩
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
theorem batch_order : Batch.Order code site := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_invoke_code : Batch.InvokeCode code site := by
  constructor <;> intro op w <;> rfl

theorem batch_invoke : Batch.Invoke text site :=
  ⟨replay_image, layout, pop, batch_order, batch_invoke_code⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_payment : Batch.Payment code site (callee 93) := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_register : Batch.RegisterPath code (callee 93) 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_layout : CellWrite.Layout code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_select : CellWrite.Select code 4435 := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_shadow : CellWrite.ShadowCode code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_shadow {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask shadow dirty : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Shadow domain v m machine d shadow dirty)
    (source : n ≠ 0 → CellWrite.Region domain v p n) (preserve : 2 ^ index &&& mask ≠ 0) :
    Link.ThroughMoves text domain
      (CellWrite.Wrote text domain v pc
        (CellWrite.shadowRAM (CellWrite.saved v m) d shadow index p n dirty)) s :=
  cell_shadow.run cell_layout cell_select replay_image hit args data source preserve

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem cell_resident : CellWrite.ResidentCode code 4435 := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_resident {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask workspace width : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Resident domain v m machine workspace width)
    (source : n ≠ 0 → CellWrite.Region domain v p n) (ordinary : 2 ^ index &&& mask = 0)
    (fits : n ≤ width) :
    Link.ThroughMoves text domain
      (CellWrite.Wrote text domain v pc
        (CellWrite.residentRAM (CellWrite.saved v m) workspace width index p n)) s :=
  cell_resident.run cell_layout cell_select replay_image hit args data source ordinary fits

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem write_wide {domain : Nat → Prop} {v : Registers} {s : Cpu} {m : RAM}
    {pc fuel machine d index p n mask workspace width table target : Nat}
    (hit : Link.AtPC text domain s fuel 4435 v m)
    (args : CellWrite.Request domain v pc m machine d index p n mask)
    (data : CellWrite.Resident domain v m machine workspace width)
    (backend : CellWrite.External domain v m workspace table target)
    (ordinary : 2 ^ index &&& mask = 0) (wide : width < n) :
    ∃ t, CellWrite.StoreCall domain v t pc (CellWrite.saved v m) 4435 machine workspace width index p n ∧
      Link.AtPC text domain s (fuel+17+14+4) target t (CellWrite.saved v m) :=
  cell_resident.wide cell_layout cell_select replay_image hit args data backend ordinary wide

open WalkBatch.Preflight in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_writers : WriteCode text site (callee 93) 4435 :=
  ⟨batch_payment, batch_register, cell_layout, cell_select, cell_shadow, cell_resident⟩

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem batch_literals {domain : Nat → Prop} {v w caller : Registers} {s : Cpu} {m : RAM}
    {pc backPC fuel workspace width p len : Nat} {id arity : UInt8}
    {work : CSource.Charge.Work} {calls : UInt32} {bs rest banks : Bytes}
    {values : List Bytes} {st : ReleaseMachine.State} {effects : ReleaseBatch.Effects ReleaseMachine.State}
    (visit : Writer v w) (entry : DequeCaller domain v caller pc)
    (space : ArgSpace domain v workspace width p len)
    (state : ArgState domain v w m workspace width p len id arity work calls bs st)
    (args : Batch.Arguments text domain s site w backPC (poolBase v) fuel m (row v id.toNat) arity)
    (read : readArgs banks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0) (limit : arity.toNat ≤ 15)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughMoves text domain
      (ArgPost text domain site v w backPC m workspace width p len id arity work calls 0 rest
        (loadArgs effects banks (values.map Arg.literal) 0 st)) s :=
  visit.startLiterals entry space state batch_writers batch_arguments args read model positive
    limit capacity

theorem batch_scan_code : Batch.ScanCode text site (callee 44) (callee 75) :=
  ⟨⟨replay_image, reader⟩, batch_scan, batch_arguments, batch_order⟩

theorem batch_scan_success : Batch.SuccessfulScan text site :=
  first_id.batch batch_scan_code

theorem batch_scan_total : Batch.TotalScan text site :=
  first_id.total batch_scan_code

theorem batch_scan_headers : Batch.HeaderScan text site :=
  first_id.headers batch_scan_code push.toGuard

/-- The later of the two batch_visit call pairs proposes walk_step.
The checks below would fail if the setup or target did not match. -/
def walkStart : Nat :=
  let calls := Replay.proposed.filter fun t => t.dest == site.start-36
  (calls.getLast?.map Transfer.pc).getD 0 - 365

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_batch_branch : WalkBatch.Branch code walkStart site := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_pop : Link.Epilogue code (walkStart+161) 80 WalkBatch.slots := by
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_dispatch : WalkBatch.Dispatch code walkStart := by
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
theorem walk_jump {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : WalkBatch.Table domain walkStart m :=
  WalkBatch.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_entry : WalkBatch.Entry code walkStart := by
  constructor
  · intro op v; rfl
  · intro op w; rfl
  · intro w; rfl

theorem walk_scan : WalkBatch.Linked text rodata dataAddress walkStart site :=
  ⟨⟨replay_image, walk_entry, walk_dispatch, walk_batch_branch, batch_scan_headers, walk_pop⟩,
    walk_jump⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_end : WalkBatch.EndCode code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_stack : WalkBatch.Locate code walkStart := by
  constructor
  intro op w
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_resume : WalkBatch.Resume code walkStart := by
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_ranges : WalkBatch.Ranges text walkStart :=
  ⟨replay_image, walk_entry, walk_end, walk_stack, walk_resume, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_count : WalkBatch.CountCode code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_revisit : WalkBatch.Revisit code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

theorem walk_continuations : WalkBatch.Continuations text walkStart :=
  ⟨walk_ranges, walk_count, walk_revisit⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_debit : WalkBatch.Debit code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_marker : WalkBatch.Marker code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl

theorem walk_flat : WalkBatch.Flat text walkStart :=
  ⟨replay_image, walk_entry, walk_marker, walk_debit, walk_pop⟩

theorem walk_packed : WalkBatch.Packed text rodata dataAddress walkStart :=
  ⟨replay_image, walk_entry, walk_debit, walk_dispatch, walk_pop, walk_jump⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_common : WalkBatch.Common code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl

theorem walk_headers : WalkBatch.Headers text rodata dataAddress walkStart :=
  ⟨walk_packed, walk_marker, walk_common⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_code : WalkBatch.LoopCode code walkStart site.reader := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_loop : WalkBatch.LoopEntry text walkStart site.reader :=
  ⟨⟨replay_image, reader⟩, walk_loop_code, walk_pop⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_body_cost : WalkBatch.Fee code walkStart := by
  constructor
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_loop_push : WalkBatch.PushLoop code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_repeat : WalkBatch.LoopStep text walkStart site.reader :=
  ⟨walk_loop, walk_body_cost, walk_loop_push, walk_resume⟩

def baseSite : Base.Site := ⟨walkStart+742, site.reader, callee 75⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_select : Base.Select code baseSite := by
  constructor
  · intro op v; rfl
  · constructor <;> intro op w <;> rfl
  · constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_pop : Link.Epilogue code (baseSite.start+78) 32 Base.slots := by
  intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_fixed : Base.Fixed code baseSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_widths {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) : Base.Widths domain m :=
  Base.Widths.of_rodata rom (by decide +kernel) (by
    unfold Base.width
    rw [CSource.BaseScan.widths]
    decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_skip : Base.Skip code baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_equality : Base.Equality code baseSite := by
  constructor
  · constructor
    · intro op w; rfl
    · decide +kernel
    · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_hash : Base.VectorCode code baseSite 47 1 13 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_join : Base.VectorCode code baseSite 10 0 14 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_chain : Base.VectorCode code baseSite 27 4 15 := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · constructor
    · constructor
      · intro op w; rfl
      · decide +kernel
      · intro w; rfl
    · intro op w; rfl

theorem base_scan : Base.Scanner text rodata dataAddress baseSite :=
  ⟨base_select, base_fixed, base_skip, base_equality, base_hash, base_join, base_chain,
    ⟨replay_image, reader⟩, batch_take, base_pop, base_widths⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_base_call : WalkBatch.BaseCall code (walkStart+192) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_base_call : WalkBatch.BaseCall code (walkStart+459) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_scan_exit : WalkBatch.ScanExit text walkStart := by
  refine ⟨walk_packed.image, walk_resume, walk_pop, ?_, ?_, ?_, ?_⟩
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constants {domain : Nat → Prop} {v : Registers} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m)
    (stack : dataAddress+rodata.length ≤ v 2-256 ∨ v 2 ≤ dataAddress)
    (cursor : dataAddress+rodata.length ≤ v 12+16 ∨ v 12+24 ≤ dataAddress) :
    WalkBatch.Constants domain v dataAddress rodata m :=
  ⟨rom, by decide +kernel, stack, cursor⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_ordinary : WalkBatch.Ordinary text rodata dataAddress walkStart baseSite :=
  ⟨base_scan, walk_scan_exit, fun _ => rfl, ordinary_base_call⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_operand_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) :
    WalkBatch.OperandTable domain walkStart m :=
  WalkBatch.OperandTable.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_operand_switch :
    WalkBatch.OperandSwitch text rodata dataAddress walkStart := by
  refine ⟨?_, ?_, ?_, walk_operand_table⟩
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_shared : WalkBatch.Shared text rodata dataAddress walkStart baseSite :=
  ⟨base_scan, walk_scan_exit, packed_base_call, fun _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_take : WalkBatch.TailTake text walkStart baseSite.take := by
  refine ⟨walk_scan_exit, base_scan.take, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_digits : WalkBatch.Digits text walkStart baseSite.take :=
  ⟨walk_take, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_reduction :
    WalkBatch.Reduction text walkStart baseSite.byte baseSite.take := by
  refine ⟨base_scan.byte, base_scan.take, walk_scan_exit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_equal : WalkBatch.Equality.Reader text walkStart (walkStart+982)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_hash : WalkBatch.Hash.Reader text walkStart (walkStart+831)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, walk_take⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_slice : WalkBatch.Slice.Reader text walkStart (walkStart+866) baseSite.take := by
  refine ⟨?_, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_operands : WalkBatch.Operands text rodata dataAddress walkStart baseSite
    (walkStart+831) (walkStart+982) (walkStart+866) :=
  ⟨walk_operand_switch, walk_shared, walk_digits, walk_reduction, walk_equal, walk_hash,
    walk_slice⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constant :
    WalkBatch.Constant.Reader text walkStart
      (((Replay.proposed.find? fun t => t.pc == walkStart+87).map Transfer.dest).getD 0)
      baseSite.take := by
  refine ⟨?_, ⟨replay_image, by decide +kernel⟩, walk_take⟩
  constructor
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_entry : Policy.Entry code (walkStart+679) := by
  constructor <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) :
    Policy.Table domain (walkStart+679) m :=
  Policy.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exit : Policy.Exit text (walkStart+679) := by
  refine ⟨base_scan.byte.toImage, ?_, ?_, ?_, ?_⟩ <;> intro op w <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_skip : Policy.Skip text (walkStart+679) baseSite.take := by
  refine ⟨policy_exit, base_scan.take, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | decide +kernel

def policyCompact : Nat := (((Replay.proposed.find? fun t => t.pc == walkStart+87).map Transfer.dest).getD 0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_literal : Policy.Literal text (walkStart+679) policyCompact := by
  refine ⟨⟨walk_constant.leaf, by decide +kernel, ?_⟩, ?_, ?_⟩
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_curve : Policy.Curve text (walkStart+679) baseSite.byte policyCompact := by
  refine ⟨⟨⟨walk_constant.leaf, by decide +kernel, ?_⟩, ?_, ?_⟩,
    base_scan.byte, ?_, by decide +kernel, ?_, ?_, ?_⟩
  all_goals first | (intro op w; rfl) | (intro w; rfl)

theorem policy_scan :
    Policy.Scanner text rodata dataAddress (walkStart+679) baseSite.byte policyCompact baseSite.take :=
  ⟨policy_entry, policy_table, policy_skip, policy_literal, policy_curve⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_sites : WalkBatch.PolicySites text rodata dataAddress walkStart
    (walkStart+679) baseSite.byte policyCompact baseSite.take := by
  refine ⟨policy_scan, walk_scan_exit, ⟨?_, by decide +kernel⟩, ?_, ?_,
    ⟨?_, by decide +kernel⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_,
    ⟨?_, by decide +kernel⟩, WalkBatch.policyReturn_jump walk_scan_exit ?_⟩
  all_goals first | (intro op w; rfl) | (intro w; rfl)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_effect :
    WalkBatch.Effect.Scanner text rodata dataAddress walkStart (walkStart+679)
      baseSite.byte policyCompact baseSite.take site := by
  refine ⟨policy_sites, walk_batch_branch, ⟨?_, ?_⟩, ?_⟩
  · intro op w; rfl
  · intro op w; rfl
  intro domain m rom
  exact WalkBatch.Effect.Table.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_kind : WalkBatch.Selector.Code code walkStart baseSite.byte (walkStart+168) 23 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_kind : WalkBatch.Selector.Code code walkStart baseSite.byte (walkStart+270) 8 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_policy_switch : WalkBatch.PackedPolicy.Switch code walkStart := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  all_goals intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_long : WalkBatch.LongSlice.Long text walkStart (walkStart+866) baseSite.take := by
  refine ⟨walk_slice, ⟨?_, ?_, by decide +kernel, ?_⟩, ?_, ?_⟩
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · constructor
    all_goals first | (intro op w; rfl) | (intro w; rfl)
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rfl
  · intro w; rfl
  all_goals intro op w; rfl

def bankSite : Nat :=
  ((Replay.proposed.find? fun t => t.pc == walkStart+573).map Transfer.dest).getD 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_entry : WalkBatch.Bank.Entry code walkStart bankSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_code : WalkBatch.Bank.Code code bankSite baseSite.byte baseSite.take (callee 44) := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem bank_relative : WalkBatch.Bank.Relative code bankSite (callee 44) (callee 58) := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · intro op w; rfl
  · decide +kernel
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

theorem walk_bank :
    WalkBatch.Bank.Reader text walkStart bankSite baseSite.byte baseSite.take (callee 44) (callee 58) :=
  ⟨bank_entry, bank_code, bank_relative, base_scan.byte, base_scan.take, batch_uleb,
    ⟨_, batch_cursor⟩, walk_scan_exit⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_policy :
    WalkBatch.PackedPolicy.Reader text rodata dataAddress walkStart
      (walkStart+679) baseSite.byte policyCompact baseSite.take (walkStart+866) := by
  refine ⟨policy_sites, walk_long, ⟨_, _, _, walk_bank⟩, packed_kind, packed_policy_switch,
    ?_, walk_take, ?_⟩
  · constructor
    · intro w; rfl
    all_goals intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_prefix : WalkBatch.Conditional.Prefix code walkStart baseSite.byte policyCompact := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩
  · exact ⟨by intro op w; rfl, by decide +kernel, by intro w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_entry : WalkBatch.Conditional.Entry code walkStart := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem if_enter : WalkBatch.Conditional.Enter code walkStart := by
  constructor
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

theorem walk_if : WalkBatch.Conditional.Reader text walkStart baseSite.byte policyCompact :=
  ⟨if_prefix, if_entry, if_enter, base_scan.byte, walk_constant.leaf, walk_scan_exit⟩

theorem walk_preflight : WalkBatch.Preflight.Code text rodata dataAddress walkStart :=
  ⟨⟨walk_headers, ⟨_, walk_scan⟩, ⟨_, _, _, _, walk_operands⟩,
    ⟨_, _, walk_constant⟩, ⟨_, _, _, _, _, walk_effect⟩,
    ⟨_, _, _, _, _, walk_policy⟩, ⟨_, walk_repeat⟩⟩,
    ⟨_, _, walk_if⟩, walk_continuations⟩

def mainScanSite : Nat :=
  let calls := Replay.proposed.filter fun t => t.dest == walkStart
  (calls[1]?.map Transfer.pc).getD 0 - 5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_loop : WalkBatch.Preflight.MainLoop code mainScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_scan : WalkBatch.Preflight.Main code mainScanSite walkStart :=
  ⟨main_loop, by intro op w; rfl⟩

def routineScanSite : Nat :=
  let calls := Replay.proposed.filter fun t => t.dest == walkStart
  (calls[0]?.map Transfer.pc).getD 0 - 5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_measure : WalkBatch.Preflight.Measure code routineScanSite := by
  constructor
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩
  · intro op w; rfl
  · exact ⟨by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_loop : WalkBatch.Preflight.RoutineLoop code routineScanSite walkStart := by
  constructor
  · exact ⟨by intro op w; rfl, by decide +kernel⟩
  · exact routine_measure
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem routine_scan : WalkBatch.Preflight.RoutineCode code routineScanSite walkStart :=
  ⟨routine_loop, by intro op w; rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem directory_loop : WalkBatch.Preflight.DirectoryLoop code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_preflight {domain : Nat → Prop} {v r : Registers} {s : Cpu} {m : RAM}
    {program : List UInt8} {dir : ReleaseControl.Directory} {fuel origin cost : Nat}
    (hit : Link.AtPC text domain s fuel (routineScanSite-31) r m)
    (args : WalkBatch.Preflight.TableArgs domain v r)
    (data : WalkBatch.Preflight.Loaded domain v m program origin dataAddress rodata dir)
    (parsed : ReleaseDirectory.parse program = some (dir,cost)) :
    WalkBatch.Preflight.Scanned text domain s v r m routineScanSite dir.routines.length dir :=
  data.preflight args directory_loop routine_scan main_scan walk_preflight hit parsed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_exit : WalkBatch.Preflight.DequeExit code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem main_span : WalkBatch.Preflight.MainSpan code routineScanSite (callee 75) := by
  constructor
  · decide +kernel
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem body_spans : WalkBatch.Preflight.BodySpans code routineScanSite (callee 75) := by
  constructor
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem span_preflight {domain : Nat → Prop} {v r : Registers} {s : Cpu} {m : RAM}
    {program : List UInt8} {plan : NanoBase.DirectorySpans.Plan} {origin cost : Nat}
    (input : WalkBatch.Preflight.AtBodies text domain s v r m routineScanSite
      program origin dataAddress rodata plan)
    (parsed : ReleaseLocations.parse program = some (plan,cost)) :
    WalkBatch.Preflight.SpansScanned text domain s v r m routineScanSite
      program origin dataAddress rodata (ReleaseLocations.directory program plan) :=
  input.preflight replay_image batch_take body_spans main_span directory_loop routine_scan
    main_scan walk_preflight parsed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem span_reject {domain : Nat → Prop} {v r caller : Registers} {s : Cpu} {m : RAM}
    {sizes : List Nat} {fuel origin len pos pc : Nat}
    (args : WalkBatch.Preflight.TableArgs domain v r)
    (bounds : WalkBatch.Preflight.SpanBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (routineScanSite-66) r m)
    (frame : WalkBatch.Preflight.DequeFrame domain v r caller pc m)
    (count : r 19 = sizes.length) (small : sizes.length ≤ 255)
    (reader : WalkBatch.Preflight.ProgramReader v m origin pos len)
    (widths : WalkBatch.Preflight.Widths v m 0 sizes)
    (first : sizes.head? ≠ some 0) (bad : NanoBase.DirectorySpans.split len pos sizes = none) :
    ∃ steps t a, Link.AtPC text domain s steps pc t a ∧
      Preserved caller t ∧ t 10 = 0 ∧ WalkBatch.Preflight.SpanWrites v 0 a m :=
  body_spans.rejectReturn deque_exit replay_image batch_take args bounds hit frame
    count small reader widths first bad

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_calls : WalkBatch.Preflight.FieldCalls code routineScanSite (callee 44) baseSite.byte := by
  constructor
  · intro p first op w; cases p <;> cases first <;> rfl
  · intro p first; cases p <;> cases first <;> decide +kernel
  · intro p first w; cases p <;> cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_tags : WalkBatch.Preflight.TagCode code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_extensions : WalkBatch.Preflight.ExtensionCode code routineScanSite := by
  constructor
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_masks : WalkBatch.Preflight.MaskCode code routineScanSite := by
  constructor
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro first op w; cases first <;> rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_code : WalkBatch.Preflight.DescriptorCode text routineScanSite :=
  ⟨replay_image, ⟨_, _, descriptor_calls, batch_uleb, base_scan.byte⟩,
    descriptor_tags, descriptor_extensions, descriptor_masks⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem descriptor_loop : WalkBatch.Preflight.DescriptorLoop code routineScanSite := by
  constructor
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem directory_code : WalkBatch.Preflight.DirectoryCode text routineScanSite dataAddress rodata :=
  ⟨descriptor_code, descriptor_loop, deque_exit, ⟨_, batch_take, body_spans, main_span⟩,
    directory_loop, ⟨_, routine_scan, main_scan, walk_preflight⟩⟩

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
theorem layout_calls : WalkBatch.Preflight.LayoutCalls code routineScanSite (callee 44) baseSite.byte := by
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
  ⟨replay_image, ⟨_, _, layout_calls, batch_uleb, base_scan.byte⟩, header_declaration, header_counts⟩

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
  live.allocated arena_choice deque_exit replay_image space request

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
  ⟨replay_image, deque_exit, arena_choice, arena_cursor, exec_entry⟩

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
  ⟨replay_image, walk_entry, walk_pop, walk_end, exec_exit, deque_exit⟩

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
theorem exec_batch : WalkBatch.Preflight.BatchContinue code routineScanSite site := by
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem exec_driver : WalkBatch.Preflight.DriverCode text routineScanSite walkStart site :=
  ⟨replay_image, exec_entry, exec_return, exec_batch, first_id, exec_exit, deque_exit⟩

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
      site (caller 11) program count (drive program count fs cur) :=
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
      site count (.routine b))
    (entry : DequeCaller domain (dequeView caller) caller pc)
    (state : ExecutionState domain (dequeView caller) m (caller 11) program count dataAddress
      rodata work calls cur fs)
    (fields : Selection (dequeView caller) m b 0) (shared : SharedDepth (dequeView caller) m cur live)
    (target : Callee (dequeView caller) m (caller 11) program count b.toNat first len peak) :
    VisitedNullary text domain s (dequeView caller) caller pc m routineScanSite walkStart owner
      site (caller 11) program count cur fs work calls live peak first len :=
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
      site program count dataAddress rodata work calls cur fs b bs live :=
  walk.readCall walk_headers walk_scan.toLayout exec_driver push.toGuard batch_invoke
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
    Nullary text domain s (dequeView caller) caller pc m routineScanSite walkStart owner site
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
      site program dir.routines.length dataAddress rodata work calls cur fs live defn.peak
      b id bs first wire.length workspace width rest
      (loadArgs effects banks (values.map Arg.literal) 0 (recordState (dispatchState st) b)) :=
  walk.loadLiterals walk_headers walk_scan.toLayout exec_driver push.toGuard batch_execute
    batch_invoke batch_writers batch_arguments entry head kind shared funded data parsed recorded
    table inputs body summary space constants regs balance clear read model positive limit capacity

open WalkBatch.Preflight ReleaseBatch in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem deque_first_literals {domain : Nat → Prop} {caller : Registers} {s : Cpu}
    {m : RAM} {workspace pc slots width first cost : Nat} {program : Bytes}
    {work : CSource.Charge.Work} {dir : ReleaseControl.Directory} {calls : UInt32}
    {b id arity : UInt8} {bs wire rest stream : Bytes} {values : List Bytes}
    {defs : List ReleaseControl.Routine} {defn : ReleaseControl.Routine}
    {effects : ReleaseBatch.Effects ReleaseMachine.State}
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
    (base : readLE m 8 (dequeView caller 10+80) = caller 11)
    (ready : ReleaseControl.definitionsUsing ReleaseControl.frame dir =
      some (ReleaseControl.Definitions.ready defs))
    (head : dir.main = b::id::bs) (kind : IsCall b) (funded : cost < work.remaining.toNat)
    (inputs : (ReleaseControl.arities dir)[id.toNat]? = some arity)
    (body : (dir.starts.2.zip dir.routines)[id.toNat]? = some (first,wire))
    (summary : defs[id.toNat]? = some defn)
    (read : readArgs dir.cursorBanks.length arity.toNat bs = some (values.map Arg.literal, rest))
    (model : LiteralEffects effects) (positive : arity.toNat ≠ 0)
    (capacity : width = 520 ∨ ∀ value ∈ values, value.length ≤ width) :
    Link.ThroughFills text domain (fun back =>
      ∃ a, RuntimeDirectory domain (dequeView caller) a program (caller 11) dataAddress rodata dir ∧
        Recorded (dequeView caller) 0 a defs ∧
        FirstCallPaths text domain back (dequeView caller) caller pc a routineScanSite walkStart
          workspace slots width site program dir dataAddress rodata work cost calls defn.peak
          b id bs first wire.length rest stream values effects) s := by
  apply (deque_launch entry ram input space header apart decision parsed initial base).map
  rintro back ⟨a, writes, data, records, launch⟩
  have saved := records defs ready
  exact ⟨a, data, saved, launch.firstCall input space header apart sep (by decide) writes data
    data.masksClear parsed saved head kind funded inputs body summary read model positive capacity
    walk_headers walk_scan.toLayout exec_driver push.toGuard batch_execute batch_invoke
    batch_writers batch_arguments⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
