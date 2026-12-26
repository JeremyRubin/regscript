import Zstd.Resident.Canonical

/-! On a non-null resident call, passing the prefix check requires
    exactly the canonical length followed by one nonempty payload
    no larger than the declared size. -/
namespace RegScript.RV64.SailProof.ZstdOp

open WordEncoding (Byte)
open Zstd.Native

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {cap base : Nat} {input field body : List Byte}

def ResidentPrefix (cap : Nat) (input : List Byte) : Prop :=
  ∃ first tail, input = sizeField cap ++ first::tail ∧ (first::tail).length ≤ cap

private theorem finishSize {n : Nat} {pref : Zstd.Prefix} (ok : finishPrefix n body = some pref) :
    pref.size = n := by
  simp only [finishPrefix,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,rest⟩ := ok
  split at rest <;> simp only [Option.bind_eq_some_iff] at rest
  · obtain ⟨_,_,_,_,_,_,last⟩ := rest
    cases last
    rfl
  obtain ⟨_,_,last⟩ := rest
  cases last
  rfl

private theorem finishBody {pref : Zstd.Prefix}
    (small : cap ≤ 131072) (nz : cap ≠ 0) (ok : finishPrefix cap body = some pref) :
    body.length ≠ 0 ∧ body.length ≤ cap := by
  have bits : RestrictedC.prefixProgram.tapeBits cap Zstd.Native.slots page = 0 := by
    change (if 131072 < cap then _ else 0) = _
    rw [if_neg (by omega)]
  have bound : cap ≤ maximum := by change cap ≤ 4000000; omega
  have flat : cap ≤ Zstd.Native.slots * page := small
  simp [finishPrefix,bits,bound,flat,nz,RestrictedC.PrefixProgram.tapeBytes,
    show RestrictedC.prefixProgram.byteBits = 8 by rfl,guard] at ok
  split at ok
  · rename_i valid
    simpa using valid
  contradiction

theorem residentPrefix_iff (small : cap ≤ 131072) (nz : cap ≠ 0) (data : base ≠ 0) :
    prefixResult base input = cap ↔ ResidentPrefix cap input := by
  constructor
  · intro read
    rw [prefixResult,if_neg data] at read
    cases ok : readPrefix input with
    | none =>
      rw [ok] at read
      exact (nz read.symm).elim
    | some pref =>
      rw [ok] at read
      change pref.size = cap at read
      simp only [readPrefix,bind,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,⟨n,tail⟩,parsed,done⟩ := ok
      have eq : n = cap := (finishSize done).symm.trans read
      subst n
      obtain ⟨nonempty,fits⟩ := finishBody small nz done
      have shape := sizeField.ofParsed small parsed
      cases tail with
      | nil => exact (nonempty rfl).elim
      | cons first rest => exact ⟨first,rest,shape,fits⟩
  rintro ⟨first,tail,rfl,fits⟩
  exact ((sizeField.shape small).result small data (by simp : 0 < (first::tail).length)).trans
    (if_pos fits)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
