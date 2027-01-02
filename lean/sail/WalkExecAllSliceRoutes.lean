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

private theorem shortFields
    (read : Slice.frame (raw++rest) = some (.op raw rest)) :
    ∃ f, raw.length = SliceOp.spanSize .short raw ∧ SliceOp.decodeWire .short raw = some f := by
  unfold Slice.frame at read
  split at read
  · rename_i tag
    rw [Wire.CPolicyFrame.fixed_prefix] at read
    split at read <;> try contradiction
    rename_i fits
    have same := (Wire.Frame.op.inj (Option.some.inj read)).1
    have size : raw.length = 2 := by
      have eq := congrArg List.length same
      rw [List.length_take] at eq
      omega
    rcases raw with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at size
    change Extensions.Packing.sliceTag a = true at tag
    exact ⟨SliceOp.compactFields a b, by simp [SliceOp.spanSize, SliceOp.compact, tag],
      by simp [SliceOp.decodeWire, SliceOp.compact, tag]⟩
  rename_i tag
  obtain ⟨f,len,spec⟩ := sliceFields read
  have full : ¬ SliceOp.compact .short raw = true := by
    cases raw with
    | nil => simp [ReleaseSliceFields.size] at len
    | cons a xs => exact tag
  exact ⟨f, by rw [SliceOp.spanSize, if_neg full]; exact len,
    by unfold SliceOp.decodeWire; rw [if_neg full]; exact spec⟩

theorem BaseEntry.shortSlice (h : BaseEntry e sites.base k pos b raw rest s w t q m work calls)
    (code : BaseLinks e.text e.bytes e.addr e.start sites) (family : b.toNat/16 = 3)
    (ready : BaseReady e sites 3 pos raw rest s t m) :
    ∃ f u, SliceInstruction b raw .short raw ∧
      raw.length = SliceOp.spanSize .short raw ∧ SliceOp.decodeWire .short raw = some f ∧
      SliceEntry e k (pos+1) b .short raw rest s u (e.start+273) sites.slice m work calls := by
  have read : Slice.frame (raw++rest) = some (.op raw rest) := by
    cases h.fields with
    | shared range _ => unfold sharedFamily at range; omega
    | slice _ read => exact read
    | _ => omega
  obtain ⟨f, len, spec⟩ := shortFields read
  obtain ⟨u, fuel, held, machine, reader, tag, dst, hit⟩ := ready
  have fits := PolicyOp.Size.AtWord.fits hit h.abi.fits fun i outside =>
    held i (by simp [volatile]; omega)
  have caller : SliceCaller e u (e.start+273) b m := by
    refine ⟨by rw [held 2 rfl, h.abi.sp], machine.trans h.abi.machine, reader.trans h.abi.reader,
      dst.trans h.abi.dst, ?_⟩
    intro back r ok same answer
    obtain ⟨_, v, kept, value, out⟩ := answer
    rw [← value]
    exact (h.caller.keep same).baseReturn code.reads.toBaseCode (held.trans kept) out
  refine ⟨f, u, ?_, len, spec, caller, fits, (held 1 rfl).trans h.abi.link, tag, h.state,
    by rw [reader]; exact h.header, h.wire, by rw [reader]; exact h.input, fuel, hit⟩
  exact .short family

theorem PackedEntry.slice {slice : Nat}
    (h : PackedEntry e 390 slice k pos b kind (raw++rest) s w m work calls)
    (packed : PackedCode e.text e.start byte policy slice product bank) (family : b.toNat/16 = 11)
    (tag : ReleaseSliceFields.policyForm kind = some form)
    (read : ReleaseSliceFields.frame form [kind] (raw++rest) = some (.op (kind::raw) rest)) :
    ∃ f u, SliceInstruction b (kind::raw) form raw ∧
      raw.length = SliceOp.spanSize form raw ∧ SliceOp.decodeWire form raw = some f ∧
      SliceEntry e k (pos+2) b form raw rest s u (e.start+433) slice m work calls := by
  obtain ⟨f, len, spec⟩ := sliceFields read
  obtain ⟨_, _, fuel, u, saved, call, state, input, hit⟩ := h
  have op : kind.toNat = SliceOp.formCode form := by
    unfold ReleaseSliceFields.policyForm at tag
    split at tag <;> cases tag <;> rfl
  have caller : SliceCaller e u (e.start+433) b m := by
    refine ⟨call.top.trans saved.args.sp, call.machine.trans saved.call.machine,
      call.reader.trans saved.call.reader, call.dst, ?_⟩
    intro back r ok same answer
    obtain ⟨_, v, kept, value, out⟩ := answer
    rw [← value]
    exact (saved.keep same).packedReturn (route := 390) packed kept out
  have long : ¬ SliceOp.compact form raw = true := by
    unfold ReleaseSliceFields.policyForm at tag
    split at tag <;> cases tag <;> simp [SliceOp.compact]
  refine ⟨f, u, .policy family tag, ?_, ?_, caller, call.fits, call.resume, call.kind.trans op, state,
    input.header, input.wire, input.input, fuel, hit⟩
  · rw [SliceOp.spanSize, if_neg long]; exact len
  unfold SliceOp.decodeWire
  rw [if_neg long]; exact spec

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
