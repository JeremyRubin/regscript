import WalkExecAllShaBudget
import WalkExecAllSegmentCursor

/-! Charging updates exactly the two receipt words. The mode, saved
  state, and resident segment descriptors survive both stores. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 32768
set_option maxHeartbeats 260000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word txget : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {svc : Link.Services} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b field sel : UInt8} {args rest xs : Bytes} {work : Work}
  {calls : UInt32} {w t u v : Registers} {a m z : RAM} {s : Cpu} {st : State}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha

variable {f : Fields} {raw : Bytes} {parts : List Bytes} {ptr sha : Nat}

theorem StreamBudget.charged
    (h : StreamBudget e t u m f ptr raw parts work)
    (above : t 2 ≤ t 10) (machine : t 10 = e.v 10) :
    StreamBudget e t u (receipt t m (bodyCost work (streamCost f raw parts))) f ptr raw parts work := by
  let pay := bodyCost work (streamCost f raw parts)
  have := h.frame.stack.top
  have same (i) (lo : i < t 2) : receipt t m pay i = m i :=
    receipt_outside _ _ _ _ (by omega)
  have eq (i n : Nat) (hi : i ≤ 1239) (old : Field t m i n) : Field t (receipt t m pay) i n :=
    (read_same _ _ (fun j l r => same j (by omega))).trans old
  have clear : SourceOp.MeterClear (t 10) ptr raw.length := by
    rw [machine]
    exact h.span.valid.2
  exact {h with
    frame := h.frame.keep (.refl _) (fun i _ hi => same i hi)
    fields := ⟨eq _ _ (by decide) h.fields.modeByte,eq _ _ (by decide) h.fields.output,
      eq _ _ (by decide) h.fields.entries,eq _ _ (by decide) h.fields.framing⟩
    span := ⟨(read_same _ _ (fun j l r => same j (by omega))).trans h.span.address,
      (read_same _ _ (fun j l r => same j (by omega))).trans h.span.size,
      paidSpan t pay h.span.value clear,h.span.valid,h.span.bounds⟩ }

theorem BaseHandler.streamDebit
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (external : readLE e.initial 8 e.workspace = 0)
    (ready : WriteState e lengths storage k pos rest st m work calls cursor)
    (machine : t 10 = e.v 10) (above : t 2 ≤ t 10)
    (h : StreamBudget e t u m f ptr raw parts work)
    (hit : Link.AtPC e.text e.domain s fuel (ext+270) u m)
    (enough : streamCost f raw parts ≤ work.remaining.toNat) :
    Link.AtPC e.text e.domain s (fuel+12) (ext+420)
      (debitRegs rv u work.spent.toNat e.workspace (fieldWord f) 0 ptr)
      (receipt t m (bodyCost work (streamCost f raw parts))) := by
  have entry := handler.ctrl.entry
  have := entry.room
  have := entry.machine
  have := h.frame.stack.top
  have := handler.arena.safe.2
  have := handler.arena.room
  have := handler.endPtr
  let pay := bodyCost work (streamCost f raw parts)
  let a := receipt t m pay
  have extSlot : readLE a 8 e.workspace = 0 := by
    have clear := handler.arena.safe.2
    unfold workspaceSize at clear
    exact (read_same _ _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))).trans
      (handler.residentReads external ready)
  have saved := h.charged above machine
  have spent : readLE m 4 (t 10+16) = work.spent.toNat := by
    rw [machine]
    exact ready.state.budget.spent
  have workspace : readLE m 8 (t 10) = e.workspace := by
    rw [machine]
    exact ready.cells.regs.fields.pointer
  have debit : rv.low (rv.plus (rv.signed 32 work.spent.toNat) (u 12)) = pay.spent.toNat := by
    rw [h.cost]
    exact PolicyOp.addPrice _ (Nat.lt_of_le_of_lt enough work.remaining.toNat_lt)
  have credit : rv.low (rv.subWord (u 10) (u 12)) = pay.remaining.toNat := by
    rw [h.cost,h.remaining]
    exact sub_units work.remaining enough
  apply hit.then_segment handler.move.image (by decide)
  rw [code.debit,h.machine,h.frame.sp,
    show rv.plus (t 10) 16 = t 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (t 10) 20 = t 10+20 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (t 10) 0 = t 10 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (ExtensionOp.base t) 1236 = ExtensionOp.base t+1236 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (ExtensionOp.base t) 1216 = ExtensionOp.base t+1216 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) spent <|
    Link.Reaches.load (fun i lo hi => entry.mapped i (by omega) (by omega)) workspace ?_
  rw [show rv.plus e.workspace 0 = e.workspace from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store debit <| Link.Reaches.store credit <|
    Link.Reaches.load (fun i lo hi => h.frame.stack.mapped i (by omega) (by omega))
      (fieldWord.read saved.fields) <|
    Link.Reaches.load (fun i lo hi => handler.arena.mapped i lo (by unfold workspaceSize; omega))
      extSlot <|
    Link.Reaches.load (fun i lo hi => h.frame.stack.mapped i (by omega) (by omega))
      saved.span.address ?_
  dsimp only
  rw [if_pos rfl]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
