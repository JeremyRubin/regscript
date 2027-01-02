import ExecHashFrame
import ExecPolicySizeTail
import WalkExecAllBaseSource
import WalkExecAllSliceEntry

/-! The base switch tail-calls PATH and CHAIN with its own
  caller's return address. The hash prologue replaces the base frame
  below the walker without consuming any operand or charging again. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t r : Registers}
  {a z m : RAM} {lengths storage slots pos cursor kind : Nat}
  {b : UInt8} {work : Work} {calls : UInt32} {args rest : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites} {site : BatchId.Site}

private theorem hashTail (which : kind = 7 ∨ kind = 14)
    (ready : BaseReady e sites kind pos args rest s t m) :
    ∃ v n, Preserved t v ∧ v 10 = t 10 ∧ v 11 = t 11 ∧ v 12 = kind ∧
      v 13 = t 13 ∧ Link.AtPC e.text e.domain s n sites.hash v m := by
  rcases which with rfl | rfl <;> exact ready

theorem BaseHandler.hashEnter
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (layout : HashOp.Layout (loadLinked e.text 0) sites.hash)
    (which : kind = 7 ∨ kind = 14) (family : b.toNat/16 = kind)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b (args++rest)
      st s a z work calls cursor w)
    (before : BeforeArgs e.v m a)
    (initial : BaseEntry e sites.base k pos b args rest s w t r m
      (Batch.unitCost work) (calls+1))
    (ready : BaseReady e sites kind pos args rest s t m) :
    ∃ v u n, let h := HashOp.saved v m
      SliceCaller e v (e.start+265) b h ∧ BaseArgs e.v v e.start b ∧
      HashOp.Active e.domain v u (e.start+265) h ∧
      u 11 = 14 ∧ u 12 = v 12 ∧ v 12 = kind ∧
      Link.AtPC e.text e.domain s n (sites.hash+18) u h ∧
      WriteState e lengths storage k (pos+1) (args++rest) (dispatchState st)
        h (Batch.unitCost work) (calls+1) cursor := by
  obtain ⟨v, _, held, machine, rd, tag, dst, hit⟩ := hashTail which ready
  have fits := PolicyOp.Size.AtWord.fits hit initial.abi.fits fun i outside =>
    held i (by simp [volatile]; omega)
  have abi : BaseArgs e.v v e.start b :=
    ⟨fits, (held 1 rfl).trans initial.abi.link, by rw [held 2 rfl, initial.abi.sp],
      machine.trans initial.abi.machine, rd.trans initial.abi.reader, tag.trans family.symm,
      dst.trans initial.abi.dst⟩
  have caller : SliceCaller e v (e.start+265) b m := by
    refine ⟨abi.sp, abi.machine, abi.reader, abi.dst, ?_⟩
    intro back h ok same answer
    obtain ⟨_, _, kept, value, out⟩ := answer
    rw [← value]
    exact (initial.caller.keep same).baseReturn handler.links.toBaseCode (held.trans kept) out
  have entry := handler.ctrl.entry
  have := abi.sp
  have := handler.space.room
  have stack : HashOp.Stack e.domain v (e.start+265) := by
    refine ⟨fits, abi.link, by omega, ?_⟩
    intro i lo hi
    unfold HashOp.base at lo hi
    by_cases low : i < e.v 2-4000
    · exact handler.space.mapped i (by omega) (by omega)
    exact entry.stack i (by omega) (by omega)
  obtain ⟨u, active, cmp, op, next⟩ := layout.enter handler.move.image hit stack
  have spills : WalkSpills e.v (HashOp.saved v m) m :=
    fun i live => HashOp.saved.keep stack.room (by omega)
  refine ⟨v, u, _, caller.keep spills, abi, active, cmp, op, tag, next, ?_⟩
  have read : ReadStep e.v m a := fun i area pos fee => before i (by omega) pos fee
  have free : bodyCost (Batch.unitCost work) 0 = Batch.unitCost work := by simp [bodyCost]
  have state := initial.state
  rw [← free] at state
  have current := paid.writeState (args := []) (rest := args++rest)
    entry handler.space handler.arena (Nat.zero_le _) read state
  rw [free] at current
  exact current.scratch entry handler.space handler.arena handler.origin fun i away =>
    HashOp.saved.keep stack.room (by unfold HashOp.base; omega)

theorem BaseHandler.hashReject {v : Registers} {pc : Nat}
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (caller : SliceCaller e v pc b m)
    (kept : CallerBytes e.v e.workspace e.width e.owner (storageBytes e.dir) e.initial m)
    (answer : PolicyOp.Answer e.text e.domain s v pc m false) :
    e.result none s := by
  have finish := handler.control.finish
  have stop := caller.status (fun _ _ => rfl) answer
  have failed := stop.failed finish.status finish.image (by decide) (by decide)
  exact ⟨m, failed.free finish.status finish.exit finish.image, kept, by simp⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
