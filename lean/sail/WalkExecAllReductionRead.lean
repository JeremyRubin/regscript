import WalkExecAllReductionFields
import ExecReductionDecode

/-! The first byte determines the encoded length. The second source
  descriptor stays zero until the vector source call overwrites it. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m h : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b x y l r flags : UInt8} {work : Work} {calls : UInt32} {extra rest : Bytes}
  {sites : BaseSites} {ok : Bool}

theorem BaseEntry.readReduction
    (initial : BaseEntry e sites.base k pos b (x::y::extra) rest s w t q m
      (Batch.unitCost work) (calls+1))
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1bca0) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ((x::y::extra)++rest)
      st s a z work calls cursor w)
    (code : BaseOp.ReductionRead (loadLinked e.text 0) sites.base sites.byte sites.source)
    (links : BaseReads e.text e.bytes e.addr e.start sites.base sites.byte)
    (form : BaseOp.ReductionEncoding x y extra l r flags ok)
    (call : TagCall e.domain t u (e.start+273) (sites.base+41) 1583 (reductionRAM t m))
    (hit : Link.AtPC e.text e.domain s fuel sites.byte u (reductionRAM t m)) :
    ∃ mem, WalkSpills e.v mem m ∧
      WriteState e lengths storage k (pos+1+(x::y::extra).length) rest (dispatchState st) mem
        (Batch.unitCost work) (calls+1) cursor ∧
      if ok then ∃ v n, BaseOp.ByteCaller e.domain t v (e.start+273) mem ∧
        v 10 = t 10 ∧ v 12 = BaseOp.base t+8 ∧ SourceOp.Args v (sites.base+403) l ∧
        readLE mem 1 (BaseOp.base t+1559) = r.toNat ∧
        readLE mem 1 (BaseOp.base t+1558) = flags.toNat ∧
        readLE mem 8 (BaseOp.base t+1560) = 0 ∧ Link.AtPC e.text e.domain s n sites.source v mem
      else PolicyOp.Answer e.text e.domain s t (e.start+273) mem false := by
  obtain ⟨mapped, above, room, apart⟩ := initial.readerSpace entry space
  have := call.stack.top
  have := call.stack.fits 2
  let total := pos+1+((x::y::extra)++rest).length
  let m1 := BaseOp.readRAM t 1583 total ((x::y::extra)++rest) (reductionRAM t m)
  let m2 := BaseOp.readRAM t 1559 total (y::(extra++rest)) m1
  have input := initial.reductionInput (sites := sites) entry space
  obtain ⟨_, steps, atByte, ram⟩ := hit
  obtain ⟨v, held, one, done, more, ready⟩ := verifier_byte links.leaf atByte ram call.link
    (call.input.symm ▸ initial.header) (fun _ => initial.wire)
    (call.input.symm ▸ input) (by rw [call.buffer]; omega)
  rw [call.input, call.buffer] at ready
  have back : Link.AtPC e.text e.domain s (fuel+12) (sites.base+41) v m1 :=
    ⟨done, steps.append more, ready⟩
  have live : BaseOp.ByteCaller e.domain t v (e.start+273) m1 :=
    ⟨call.keep held (fun i lo _ => BaseOp.readRAM.keep _ (by omega) (by omega)),
      (held 8 rfl).trans call.machine, (held 9 rfl).trans call.dest, (held 18 rfl).trans call.reader⟩
  have test := code.present v
  rw [show v 10 = 1 from one, if_neg (by decide)] at test
  have tail : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m1 (y::(extra++rest)) :=
    BaseOp.readRAM.tail input (by omega) (by omega)
  obtain ⟨p, saved, next⟩ := code.pair.run links.leaf (back.then_tail links.leaf.toImage
    (by decide) test) live (by decide) above initial.header (fun _ => initial.wire) tail
  have check := code.checked p
  rw [show p 10 = 1 from saved.result, if_neg (by decide)] at check
  have high : readLE m2 1 (BaseOp.base t+1583) = x.toNat :=
    (read_same _ _ (fun i lo hi => BaseOp.readRAM.keep _ (by omega) (by omega))).trans BaseOp.readRAM.value
  obtain ⟨mem, same, reader, selector, flag, result⟩ :=
    code.decode links.code links.entry.toLayout links.leaf (next.then_tail links.leaf.toImage
      (by decide) check) saved.toByteCaller mapped above initial.header initial.wire apart
      (rest := rest) (BaseOp.readRAM.tail tail (by omega) (by omega)) high BaseOp.readRAM.value form
  have keep (i : Nat) (away : i < BaseOp.base t+1558 ∨
      BaseOp.base t+1560 ≤ i ∧ i < BaseOp.base t+1583 ∨ BaseOp.base t+1584 ≤ i)
      (pos : i < t 11+16 ∨ t 11+24 ≤ i) : mem i = reductionRAM t m i :=
    (same i (by omega) (by omega) pos).trans ((BaseOp.readRAM.keep i (by omega) pos).trans
      (BaseOp.readRAM.keep i (by omega) pos))
  obtain ⟨_, spills, current⟩ := initial.readState entry space arena origin before paid
    (mem := mem) (fun i away pos => (keep i (by omega) pos).trans (reductionRAM.keep (by omega))) reader
  refine ⟨mem, spills, current, ?_⟩
  split at result
  · rename_i valid
    rw [if_pos valid]
    obtain ⟨_, _, caller, value, fetched⟩ := result
    obtain ⟨_, _, active, machine, out, args, entered⟩ :=
      code.invoke links.leaf.toImage fetched caller room value
    have zero : readLE mem 8 (BaseOp.base t+1560) = 0 :=
      (read_same _ _ (fun i lo hi => keep i (by omega) (by omega))).trans reductionRAM.zero
    exact ⟨_, _, active, machine, out, args, selector, flag, zero, entered⟩
  rename_i invalid
  rw [if_neg invalid]
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
