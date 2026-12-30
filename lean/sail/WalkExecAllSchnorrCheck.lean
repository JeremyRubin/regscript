import ExecPolicySchnorr
import ExecPolicySchnorrLookup
import WalkExecAllPolicyFinish
import WalkExecAllSchnorrModel
import WalkExecAllServiceRun
import WalkExecAllPairWrite
import WalkExecAllSchnorrRead

/-! A completed signature service checks a literal or an existing
  register. The callback and the lookup use disjoint scratch slots. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor ptr fuel pc cost : Nat}
  {b hi lo off sel : UInt8} {work : Work} {calls : UInt32} {args rest xs : Bytes}
  {policy writer cell take reader : Nat} {sites : BaseSites}
  {site : BatchId.Site} {effects : ReleaseControl.Effects State} {defs : List Routine}

variable {back : Cpu} {l r msg : UInt8} {reply : Option Bool}

theorem BaseHandler.schnorrCheck
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (code : PolicyOp.Schnorr.ClaimCode (loadLinked e.text 0) policy sites.source)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b
      ([36,l,r,msg] ++ rest) st s a z work calls cursor w)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc h e.site e.owner)
    (call : PackedCall e.domain w t (e.site+216) (e.start+357) b 36 h)
    (spills : WalkSpills e.v m h) (read : ReadStep e.v m a)
    (ready : WriteState e lengths storage k (pos+1+4) rest (dispatchState st) m
      (Batch.unitCost work) (calls+1) cursor)
    (top : PolicyOp.base t+640 = t 2) (enough : cost ≤ (dispatchState st).remaining)
    (out : PolicyOp.Schnorr.Result e.text e.domain t (e.start+357) policy
      (receipt t m (bodyCost (Batch.unitCost work) cost)) reply back) :
    Run (e.model (invariant e (Cells e lengths storage)) effects defs) back
      (signatureCheck (dispatchState st) b cost reply)
      (e.live (invariant e (Cells e lengths storage)) k (pos+1+4) rest) := by
  have entry := handler.ctrl.entry
  have sp := call.top.trans saved.args.sp
  obtain ⟨held,changed,state⟩ := policyMeter (next := bodyCost (Batch.unitCost work) cost)
    entry (call.machine.trans saved.call.machine) spills read ready.state
  have current := paid.writeState (args := [36,l,r,msg]) (rest := rest)
    entry handler.space handler.arena enough changed state
  obtain ⟨p,delta,result⟩ := out
  have live := current.scratch (z := p) entry handler.space handler.arena handler.origin
    (fun i away => delta i (by omega) (by omega))
  have keep : WalkSpills e.v p h :=
    fun i area => (delta i (by omega) (by omega)).trans (held i area)
  cases reply with
  | none =>
    exact live.policyFinish handler (ok := false)
      (saved.packedPolicyStatus handler.control.effect keep result)
  | some bit =>
    change PolicyOp.Schnorr.Completed _ _ _ _ _ _ _ bit at result
    unfold PolicyOp.Schnorr.Completed at result
    change Run _ _ (if matchesVerdict (dispatchState st) (b.toNat%16) bit then
      some {dispatchState st with remaining := (dispatchState st).remaining-cost} else none) _
    unfold matchesVerdict
    rw [← call.dst]
    split <;> rename_i small
    · rw [if_pos small] at result
      obtain ⟨_,u,active,value,hit⟩ := result
      have machine := call.machine.trans saved.call.machine
      have room : t 10+352 ≤ 2^64 := by rw [machine,entry.machine]; exact entry.room
      let i : Register := ⟨t 13, by omega⟩
      have check := code.run (xs := st.registers i) handler.move.move.entry.toLayout
        handler.move.image hit active small room value
      have resolve : ∃ a, (∀ j, j < PolicyOp.base t+544 ∨ PolicyOp.base t+560 ≤ j → a j = p j) ∧
          PolicyOp.Answer e.text e.domain back t (e.start+357) a
            (st.registers i == ReleaseWords.predicate bit) := by
        apply check
        intro v n args ptr out next
        have idx : (t 13).toUInt8.toNat = t 13 := by
          exact Nat.mod_eq_of_lt (by omega)
        have fits : (t 13).toUInt8.toNat < 15 := by omega
        have sel : (⟨(t 13).toUInt8.toNat, fits⟩ : Register) = i := Fin.ext idx
        have read := handler.access.registers.read handler.move.select handler.move.image next
          args fits entry handler.arena live.cells.regs (ptr.trans machine)
          (by have := handler.gap; omega) handler.endPtr
        rw [sel] at read
        exact read
      obtain ⟨a,same,answer⟩ := resolve
      have next := live.scratch (z := a) entry handler.space handler.arena handler.origin
        (fun j away => same j (by omega))
      have held : WalkSpills e.v a h := fun j area => (same j (by omega)).trans (keep j area)
      exact next.policyFinish handler (saved.packedPolicyStatus handler.control.effect held answer)
    rw [if_neg small] at result
    exact live.policyFinish handler (saved.packedPolicyStatus handler.control.effect keep result)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
