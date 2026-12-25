import WalkExecAllSliceEntry
import ExecPolicySizeTail

/-! The short form reuses the base call's return address. The packed
  forms consume their kind byte before entering the same slice body. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl Verifier CSource.Charge

variable {e : Main} {k : Scope} {s : Cpu} {w t q : Registers} {m : RAM}
  {pos policy byte product bank : Nat} {b kind : UInt8} {sites : BaseSites}
  {form : ReleaseSliceFields.Form} {work : Work} {calls : UInt32} {raw rest : Bytes}

private theorem sliceFields {pre : Bytes}
    (read : ReleaseSliceFields.frame form pre (raw++rest) = some (.op (pre++raw) rest)) :
    ∃ f, raw.length = ReleaseSliceFields.size form ∧ ReleaseSliceFields.decode form raw = some f := by
  obtain ⟨args, _, f, shape, _, len, spec⟩ := ReleaseSliceFields.operands read
  have eq : raw = args := List.append_cancel_left (Wire.Frame.op.inj shape).1
  rw [eq]
  exact ⟨f, len, spec⟩

theorem BaseEntry.shortSlice (h : BaseEntry e sites.base k pos b raw rest s w t q m work calls)
    (code : BaseLinks e.text e.bytes e.addr e.start sites) (family : b.toNat/16 = 3)
    (ready : BaseReady e sites 3 pos raw rest s t m) :
    ∃ f u, ReleaseSliceFields.instruction b raw = some f ∧
      raw.length = ReleaseSliceFields.size .short ∧ ReleaseSliceFields.decode .short raw = some f ∧
      SliceEntry e k (pos+1) b .short raw rest s u (e.start+356) sites.slice m work calls := by
  have read : ReleaseSliceFields.frame .short [] (raw++rest) = some (.op raw rest) := by
    cases h.fields with
    | shared range _ => unfold sharedFamily at range; omega
    | slice _ read => exact read
    | _ => omega
  obtain ⟨f, len, spec⟩ := sliceFields read
  obtain ⟨u, fuel, held, machine, reader, tag, dst, hit⟩ := ready
  have fits := PolicyOp.Size.AtWord.fits hit h.abi.fits fun i outside =>
    held i (by simp [volatile]; omega)
  have caller : SliceCaller e u (e.start+356) b m := by
    refine ⟨by rw [held 2 rfl, h.abi.sp], machine.trans h.abi.machine, reader.trans h.abi.reader,
      dst.trans h.abi.dst, ?_⟩
    intro back r ok same answer
    obtain ⟨_, v, kept, value, out⟩ := answer
    rw [← value]
    exact (h.caller.keep same).baseReturn code.reads.toBaseCode (held.trans kept) out
  refine ⟨f, u, ?_, len, spec, caller, fits, (held 1 rfl).trans h.abi.link, tag, h.state,
    by rw [reader]; exact h.header, h.wire, by rw [reader]; exact h.input, fuel, hit⟩
  unfold ReleaseSliceFields.instruction
  rw [if_pos family]
  exact spec

theorem PackedEntry.slice {slice : Nat}
    (h : PackedEntry e 286 slice k pos b kind (raw++rest) s w m work calls)
    (packed : PackedCode e.text e.start byte policy slice product bank) (family : b.toNat/16 = 11)
    (tag : ReleaseSliceFields.policyForm kind = some form)
    (read : ReleaseSliceFields.frame form [kind] (raw++rest) = some (.op (kind::raw) rest)) :
    ∃ f u, ReleaseSliceFields.instruction b (kind::raw) = some f ∧
      raw.length = ReleaseSliceFields.size form ∧ ReleaseSliceFields.decode form raw = some f ∧
      SliceEntry e k (pos+2) b form raw rest s u (e.start+450) slice m work calls := by
  obtain ⟨f, len, spec⟩ := sliceFields read
  obtain ⟨_, _, fuel, u, saved, call, state, input, hit⟩ := h
  have op : kind.toNat = SliceOp.formCode form := by
    unfold ReleaseSliceFields.policyForm at tag
    split at tag <;> cases tag <;> rfl
  have caller : SliceCaller e u (e.start+450) b m := by
    refine ⟨call.top.trans saved.args.sp, call.machine.trans saved.call.machine,
      call.reader.trans saved.call.reader, call.dst, ?_⟩
    intro back r ok same answer
    obtain ⟨_, v, kept, value, out⟩ := answer
    rw [← value]
    exact (saved.keep same).packedReturn (route := 286) packed kept out
  refine ⟨f, u, ?_, len, spec, caller, call.fits, call.resume, call.kind.trans op, state,
    input.header, input.wire, input.input, fuel, hit⟩
  simp [ReleaseSliceFields.instruction, family, guard, tag, spec]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
