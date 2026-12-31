import ZstdRawBlock
import ZstdRawPrefix
import ZstdRepeatRun
import ZstdBlockDirect

/-! Direct raw literals cannot form a successful sequence-free decode.
  A large enough declaration passes the prefix check but necessarily
  exceeds the actual literal count. Nonempty blocks still write their
  literals before z16_decode rejects the final position. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def rawLiterals (declared : Nat) (f : RunForm) (xs : List Byte) :=
  if f.width+xs.length+1 ≤ declared then xs else []

def rawStart (v : Registers) (f : RunForm) := v 11+(sizeField (v 14)).length+f.width

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc : Nat} {f : RunForm} {xs : List Byte}

theorem zstdRawVerdict (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : LiteralEntry domain v m (f.raw xs))
    (fits : xs.length < f.capacity)
    (apart : 1 < (rawLiterals (v 14) f xs).length →
      rawStart v f+xs.length ≤ v 13 ∨ v 13+xs.length ≤ rawStart v f) :
    let out := rawLiterals (v 14) f xs
    Link.ThroughFills text domain (WithCopy domain (v 13) (rawStart v f) out.length (fun back =>
      ∃ r z, Preserved v r ∧ r 10 = 0 ∧
        (∀ i x, out[i]? = some x → (z (v 13 + i)).toNat = x.toNat) ∧
        Link.AtPC text domain back 307 pc r z)) s := by
  dsimp only
  by_cases enough : f.width+xs.length+1 ≤ v 14
  case neg =>
    rw [rawLiterals, if_neg enough]
    apply (zstdRawPrefixReject (declared := v 14) (f := f) (xs := xs)
      entry ram link h.toDirectEntry h.source h.small (.inr (by omega))).map
    rintro back ⟨w, r, _, same, status, returned⟩
    exact .done (by decide) ⟨r, _, same, status, by simp, returned.weaken 164⟩
  rw [rawLiterals, if_pos enough] at apart ⊢
  have valid : prefixResult (v 11) (rawBody (v 14) f xs) = v 14 := by
    have := h.space
    have := h.dataAbove
    rw [rawPrefix h.small (by omega), if_pos enough]
  apply (zstdToBlock entry ram h.toDirectEntry h.source valid).map
  rintro back ⟨w, u, args, frame, call, hit⟩
  have layout := h.layout w (by rw [RunForm.rawLength]; exact Nat.le_trans enough h.small)
  obtain ⟨ready, bytes⟩ := Block.LiteralInput.fromCall h layout frame call hit
  have run := Block.rawAt fits bytes
  have size : u 12 = Block.used u (frameRAM v (parsed v w m (sizeField (v 14) ++ f.raw xs)))+1 := by
    rw [call.len, layout.len, RunForm.rawLength, Block.used, Block.cost, run.mode,
      if_pos rfl, run.header, run.count]
  have := call.limit
  have := run.count
  by_cases empty : xs.length = 0
  · have reject := Block.zstdBlockNoSequences hit ready call.link (by rw [run.mode]; decide)
      (by omega) (by omega) run.last
    rw [if_pos (.inr (by omega))] at reject
    obtain ⟨r, z, same, status, returned⟩ :=
      Block.rejectedDirect h.toDirectEntry link args frame call reject
    apply WithCopy.done (by omega)
    exact ⟨r, z, same, status, by simp [List.length_eq_zero_iff.mp empty], returned.weaken 64⟩
  have input := Block.residentInput h layout call ready run.mode (by omega) (by omega) size run.last
  have start : u 11+Block.width u (frameRAM v (parsed v w m (sizeField (v 14) ++ f.raw xs))) =
      rawStart v f := by rw [call.data, layout.ptr, run.header, rawStart]
  have result := Block.zstdRawBlock hit input call.link (by rw [run.count, start]; exact apart)
  rw [run.count, start] at result
  apply result.map
  rintro resume ⟨t, z, same, ok, written, returned⟩
  obtain ⟨r, intact, status, done⟩ :=
    written.finish h link args frame call run.count same ok returned
  rw [decide_eq_false (by omega)] at status
  refine ⟨r, z, intact, status, ?_, done⟩
  intro i x mem
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp mem
  rw [written.bytes i (by omega)]
  exact run.bytes i x mem

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
