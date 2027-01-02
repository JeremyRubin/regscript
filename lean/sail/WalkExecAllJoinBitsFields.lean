import WalkExecAllBaseFetch
import WalkExecAllJoinBitsCompute
import ExecJoinBitsRead

/-! Read the entire packed JOIN_BITS payload. The byte reader advances
  by three on all paths, including an out-of-range shift. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {st : State} {s : Cpu} {w t u q : Registers}
  {a z m : RAM} {lengths storage slots pos cursor fuel : Nat}
  {b l r shift : UInt8} {work : Work} {calls : UInt32} {rest : Bytes}
  {sites : BaseSites}

theorem BaseEntry.readJoin
    (initial : BaseEntry e sites.base k pos b [l,r,shift] rest s w t q m
      (Batch.unitCost work) (calls+1))
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (arena : ArenaSpace e.domain e.v e.workspace slots e.width)
    (origin : e.addr = 0x1bca0) (before : BeforeArgs e.v m a)
    (paid : Paid e (invariant e (Cells e lengths storage)) k pos b ([l,r,shift]++rest)
      st s a z work calls cursor w)
    (code : BaseOp.JoinRead (loadLinked e.text 0) sites.base sites.byte sites.source)
    (links : BaseReads e.text e.bytes e.addr e.start sites.base sites.byte)
    (call : TagCall e.domain t u (e.start+273) (sites.base+136) 1560 m)
    (hit : Link.AtPC e.text e.domain s fuel sites.byte u m) :
    ∃ mem, WalkSpills e.v mem m ∧
      WriteState e lengths storage k (pos+4) rest (dispatchState st) mem
        (Batch.unitCost work) (calls+1) cursor ∧
      if 64 < (shift%128).toNat then PolicyOp.Answer e.text e.domain s t (e.start+273) mem false
      else ∃ v n, BaseOp.Writer e.domain t v (e.start+273) mem ∧ BaseOp.JoinFields v l r shift ∧
        readLE mem 1 (BaseOp.base t+1583) = r.toNat ∧
        readLE mem 1 (BaseOp.base t+1559) = (shift%128).toNat ∧
        Link.AtPC e.text e.domain s n (sites.base+154) v mem := by
  obtain ⟨mapped, above, _, apart⟩ := initial.readerSpace entry space
  have := call.stack.top
  have := call.stack.fits 2
  let total := pos+1+([l,r,shift]++rest).length
  let m1 := BaseOp.readRAM t 1560 total (l::r::shift::rest) m
  let m2 := BaseOp.readRAM t 1583 total (r::shift::rest) m1
  let m3 := BaseOp.readRAM t 1559 total (shift::rest) m2
  let mem := storeLE m3 1 (BaseOp.base t+1559) (shift%128).toNat
  have input : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m
      (l::r::shift::rest) := initial.input
  obtain ⟨_, steps, atByte, ram⟩ := hit
  obtain ⟨v, held, one, done, more, ready⟩ := verifier_byte links.leaf atByte ram call.link
    (call.input.symm ▸ initial.header) (fun _ => initial.wire)
    (call.input.symm ▸ input) (by rw [call.buffer]; omega)
  rw [call.input, call.buffer] at ready
  have back : Link.AtPC e.text e.domain s (fuel+12) (sites.base+136) v m1 :=
    ⟨done, steps.append more, ready⟩
  have live : BaseOp.ByteCaller e.domain t v (e.start+273) m1 :=
    ⟨call.keep held (fun i lo _ => BaseOp.readRAM.keep _ (by omega) (by omega)),
      (held 8 rfl).trans call.machine, (held 9 rfl).trans call.dest, (held 18 rfl).trans call.reader⟩
  have test := code.present v
  rw [show v 10 = 1 from one, if_neg (by decide)] at test
  have tail : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m1
      (r::shift::rest) := BaseOp.readRAM.tail input (by omega) (by omega)
  obtain ⟨p, saved, next⟩ := code.right.run links.leaf (back.then_tail links.leaf.toImage
    (by decide) test) live (by decide) above initial.header (fun _ => initial.wire) tail
  have check := code.checked p
  rw [show p 10 = 1 from saved.result, if_neg (by decide)] at check
  have last : OperandReader (t 11) (e.caller 11+(e.activation.origin e.dir)) total m2 (shift::rest) :=
    BaseOp.readRAM.tail tail (by omega) (by omega)
  obtain ⟨j, final, atLast⟩ := code.amount.run links.leaf (next.then_tail links.leaf.toImage
    (by decide) check) saved.toByteCaller (by decide) above initial.header (fun _ => initial.wire) last
  have valid := code.valid j
  rw [show j 10 = 1 from final.result, if_neg (by decide)] at valid
  have high : readLE m3 1 (BaseOp.base t+1560) = l.toNat := by
    refine (read_same (mem := m3) (other := m1) _ _ ?_).trans BaseOp.readRAM.value
    exact fun i lo hi => (BaseOp.readRAM.keep i (by omega) (by omega)).trans
      (BaseOp.readRAM.keep i (by omega) (by omega))
  have low : readLE m3 1 (BaseOp.base t+1583) = r.toNat :=
    (read_same _ _ (fun i lo hi => BaseOp.readRAM.keep _ (by omega) (by omega))).trans BaseOp.readRAM.value
  have result := code.decode links.code links.entry.toLayout links.leaf.toImage
    (atLast.then_tail links.leaf.toImage (by decide) valid) final.toByteCaller mapped high low
    BaseOp.readRAM.value
  have same (i : Nat) (away : i ≠ BaseOp.base t+1559) : mem i = m3 i :=
    store_outside _ _ _ _ _ (by omega)
  have keep (i : Nat) (area : i < BaseOp.base t ∨ t 2 ≤ i)
      (rd : i < t 11+16 ∨ t 11+24 ≤ i) : mem i = m i := by
    rw [same i (by omega)]
    unfold m3 m2 m1
    rw [BaseOp.readRAM.keep i (by omega) rd, BaseOp.readRAM.keep i (by omega) rd,
      BaseOp.readRAM.keep i (by omega) rd]
  have after := BaseOp.readRAM.tail (pos := 1559) last (by omega) (by omega)
  obtain ⟨_, spills, state⟩ := initial.readState entry space arena origin before paid keep
    (after.keep (fun i _ => same i (by omega)))
  refine ⟨mem, spills, state, ?_⟩
  dsimp only at result
  split at result
  · rename_i big
    rw [if_pos big]
    exact result
  rename_i small
  rw [if_neg small]
  obtain ⟨_, _, active, fields, hit⟩ := result
  exact ⟨_, _, active, fields, (read_same _ _ (fun i lo hi => same i (by omega))).trans low,
    read_store _ _ _ _ (shift%128).toNat_lt, hit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
