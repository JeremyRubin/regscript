import WalkExecAllExtensionByte
import ExecExtensionTrim
import WalkExtendedSimple

/-! The signed TRIM tag selects the operand count in scan mode.
  Execution masks it back to the original byte before invoking trim. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.Trim

private theorem signedByte (b : UInt8) : rv.mask (rv.signed 8 b.toNat) 255 = b.toNat :=
  (show ∀ i : Fin 256, rv.mask (rv.signed 8 i.val) 255 = i.val by decide +kernel) b.toFin

theorem ExtensionEntry.trimTag {region : UInt8}
    (h : ExtensionEntry e lengths storage k pos (region::rest) b st s a m work calls cursor
      (ext+66) w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (simple : Extended.Simple (loadLinked e.text 0) ext sites.byte) :
    ∃ q z, ExtensionEntry e lengths storage k (pos+1) rest b st s a z work calls cursor (ext+436)
      w t q ∧ rv.mask (q 10) 255 = region.toNat := by
  obtain ⟨r, c, current, slot⟩ := h.readField handler simple.trim (by decide)
  obtain ⟨n, hit⟩ := current.hit
  let q := put r 10 (rv.signed 8 region.toNat)
  have next : Link.AtPC e.text e.domain s (n+2) (ext+436) q c := by
    have := current.frame.stack.top
    have := current.frame.stack.fits 2
    apply hit.then_segment handler.move.image (by decide)
    change Link.Reaches _ (runSegment _ rv 2 (ext+71) r) _ _
    rw [simple.trimMode, current.frame.sp,
      show rv.plus (ExtensionOp.base t) 1240 = ExtensionOp.base t+1240 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => current.frame.stack.mapped i (by omega) (by omega))
      slot ?_
    rw [if_pos current.execute]
    exact .tail _ _ _ _
  exact ⟨q,c,⟨current.ready,current.caller,current.before,current.machine,current.reader,current.dst,
    current.frame.put 10 _ (by decide),current.state,current.dest,current.table,current.rd,
    current.execute,_,next⟩, signedByte region⟩

theorem ExtensionEntry.trimRow {pc id : Nat} {v : Registers}
    (h : ExtensionEntry e lengths storage k pos rest b st s a m work calls cursor pc w t u)
    (handler : BaseHandler e lengths storage slots site policy take reader sites writer cell)
    (sp : v 2 = u 2) (rd : v 11 = t 11) :
    ∃ first cap count, id < st.banks.length →
      (∃ bank, st.banks[id]? = some bank ∧ first < cap ∧ count = bank.values.length ∧ count ≤ cap) ∧
      ExtensionOp.Trim.Bank e.domain v (poolBase e.v+24 * id) first cap count m ∧
      (poolBase e.v+24 * id+24 ≤ e.caller 11+e.activation.origin e.dir ∨
        e.caller 11+e.activation.origin e.dir+(pos+rest.length) ≤ poolBase e.v+24 * id) := by
  by_cases valid : id < st.banks.length
  · let bank := st.banks[id]
    have found : st.banks[id]? = some bank := List.getElem?_eq_getElem valid
    obtain ⟨d, first, row, _⟩ := h.ready.cells.rows.row id bank found
    have := h.caller.inner.top.trans h.caller.args.sp
    have := h.frame.sp
    have := h.frame.stack.top
    have := h.reader
    have := h.ready.cells.rows.limit
    have := handler.space.wire
    have size := h.ready.state.driver.bounds.2
    change e.activation.origin e.dir + (pos+rest.length) ≤ e.program.length at size
    refine ⟨first,d.capacity,bank.values.length,fun _ =>
      ⟨⟨bank,found,row.row.cursor,rfl,row.row.live⟩,
        ⟨row.row.room,row.row.mapped,?_,?_,row.row.capacity,row.row.start,row.row.countEq,
          row.row.cursor,row.row.live,row.row.small⟩,?_⟩⟩
    all_goals unfold poolBase; omega
  exact ⟨0,0,0,fun bad => (valid bad).elim⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
