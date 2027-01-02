import ExecDigitsDecode
import WalkExecAllBaseBodies
import WalkExecAllBaseMemory

/-! The scanner chooses the physical length before normalizing the
  offset. A successful read advances by the encoded length only. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {s : Cpu} {w t q : Registers} {a z m : RAM}
  {base pos slots lengths storage cursor : Nat} {b hi lo off : UInt8} {rest : Bytes}
  {st : State} {work : Work} {calls : UInt32}

theorem digitsShape {x : UInt8} {tail : Bytes} (size : tail.length = digitsRest x) :
    ∃ lo extra hi off ok, tail = lo::extra ∧ BaseOp.DigitEncoding x extra hi off ok := by
  unfold digitsRest at size
  split at size
  · rename_i tag
    obtain ⟨lo,rfl⟩ := List.length_eq_one_iff.mp size
    exact ⟨lo, [], _, _, _, rfl, .short tag⟩
  rename_i tag
  obtain ⟨lo, off, rfl⟩ : ∃ lo off, tail = [lo, off] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two tail size⟩
  exact ⟨lo, [off], _, _, _, rfl, .long off tag⟩

theorem BaseEntry.digitsMemory {x : UInt8} {extra : Bytes} {ok : Bool} {sites : BaseSites}
    (initial : BaseEntry e sites.base k pos b (x::lo::extra) rest s w t q m (Batch.unitCost work) (calls+1))
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1bca0) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ((x::lo::extra)++rest)
      st s a z work calls cursor w)
    (code : BaseOp.DigitsRead (loadLinked e.text 0) sites.base sites.byte sites.source)
    (links : BaseReads e.text e.bytes e.addr e.start sites.base sites.byte)
    (form : BaseOp.DigitEncoding x extra hi off ok) {u : Registers} {fuel : Nat} :
    let total := pos+1+((x::lo::extra)++rest).length
    let m1 := BaseOp.readRAM t 1583 total ((x::lo::extra)++rest) m
    BaseOp.ByteCaller e.domain t u (e.start+273) m1 →
    readLE m1 1 (BaseOp.base t+1583) = x.toNat →
    Link.AtPC e.text e.domain s fuel (sites.base+202) u m1 →
    ∃ r, ReadStep e.v r a ∧ WalkSpills e.v r m ∧
      WriteState e lengths storage k (pos+1+(x::lo::extra).length) rest (dispatchState st) r
        (Batch.unitCost work) (calls+1) cursor ∧
      if ok then ∃ v n, Mapped e.domain 1648 (BaseOp.base t) ∧
        BaseOp.ByteCaller e.domain t v (e.start+273) r ∧ v 10 = t 10 ∧ v 12 = BaseOp.base t+8 ∧
        SourceOp.Args v (sites.base+219) (hi.toNat/2).toUInt8 ∧
        readLE r 1 (BaseOp.base t+1583) = hi.toNat ∧ readLE r 1 (BaseOp.base t+1559) = lo.toNat ∧
        readLE r 1 (BaseOp.base t+1560) = off.toNat ∧ Link.AtPC e.text e.domain s n sites.source v r
      else PolicyOp.Answer e.text e.domain s t (e.start+273) r false := by
  intro total m1 live high hit
  obtain ⟨mapped, above, room, apart⟩ := initial.readerSpace entry space
  have := initial.active.stack.top
  let m2 := BaseOp.readRAM t 1559 total (lo::(extra++rest)) m1
  have input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m1 (lo::(extra++rest)) :=
    BaseOp.readRAM.tail initial.input (by omega) (by omega)
  obtain ⟨q, saved, next⟩ := code.low.run links.leaf hit live (by decide) above
    initial.header (fun _ => initial.wire) input
  have check := code.lowCheck q
  rw [show q 10 = 1 from saved.result, if_neg (by decide)] at check
  have kept : readLE m2 1 (BaseOp.base t+1583) = x.toNat :=
    (read_same _ _ (fun i lo hi => BaseOp.readRAM.keep _ (by omega) (by omega))).trans high
  obtain ⟨r, same, reader, first, offset, result⟩ :=
    code.decode links.code links.entry.toLayout links.leaf
      (next.then_tail links.leaf.toImage (by decide) check) saved.toByteCaller
      mapped above initial.header initial.wire apart (rest := rest)
      (BaseOp.readRAM.tail input (by omega) (by omega)) kept form
  obtain ⟨changes, spills, current⟩ := initial.readState entry space arena origin before paid
    (mem := r) (fun i away pos => (same i (by omega) (by omega) pos).trans
      ((BaseOp.readRAM.keep i (by omega) pos).trans (BaseOp.readRAM.keep i (by omega) pos))) reader
  refine ⟨r, changes, spills, current, ?_⟩
  split at result
  · rename_i valid
    rw [if_pos valid]
    obtain ⟨_, _, caller, value, fetched⟩ := result
    obtain ⟨_, active, machine, out, args, entered⟩ :=
      code.invoke links.leaf.toImage fetched caller room value
    have low : readLE r 1 (BaseOp.base t+1559) = lo.toNat :=
      (read_same _ _ (fun i l h => same i (by omega) (by omega) (by omega))).trans BaseOp.readRAM.value
    exact ⟨_, _, mapped, active, machine, out, args, first, low, offset, entered⟩
  rename_i invalid
  rw [if_neg invalid]
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
