import ExecPolicyArithResultStores
import ExecPolicyWriteWordBytes

/-! Arithmetic, comparison, and product results all use the same
little-endian byte stores starting at offset 16. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {m : RAM} {sp : Nat}

variable {n k : Nat}

def output (sp : Nat) (m : RAM) (n : Nat) :=
  WriteWord.storeBytes m (sp+16) n 8

theorem output.keep (away : k < sp+16 ∨ sp+24 ≤ k) : output sp m n k = m k :=
  WriteWord.storeBytes.keep away

theorem output.value (room : sp+24 < 2^64) (mapped : Mapped domain 8 (sp+16)) :
    SourceOp.Borrow domain (output sp m n) (sp+16) (ReleaseWords.word n) :=
  WriteWord.storeBytes.value room mapped

theorem emit.reaches {next : Trace} {endAt : Link.Exit} (room : sp+24 < 2^64)
    (done : Link.Reaches domain next (output sp m n) endAt) :
    Link.Reaches domain (emit rv sp n next) m endAt := by
  have offset (i : Nat) (small : i ≤ 23) : rv.plus sp i = sp + i := Nat.mod_eq_of_lt (by omega)
  unfold emit
  rw [offset 16 (by decide), offset 17 (by decide), offset 18 (by decide), offset 19 (by decide),
    offset 20 (by decide), offset 21 (by decide), offset 22 (by decide), offset 23 (by decide)]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact done

theorem output.word_mod (n : Nat) : ReleaseWords.word (n%2^64) = ReleaseWords.word n := by
  simpa [ReleaseWords.word, VM.unsigned_bigEndian_mod] using VM.bigEndian_unsigned (VM.bigEndian n 8)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
