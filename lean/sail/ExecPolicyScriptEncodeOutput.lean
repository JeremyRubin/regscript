import ExecPolicyScriptEncodeCode

/-! A recursive call may touch only the bytes at and above its
  cursor. This keeps earlier digits readable while the sign is set. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptEncode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyEncode

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM}
  {text : List Nat} {site pc fuel dst n d : Nat} {x : UInt64}

def Output (text : List Nat) (domain : Nat → Prop) (s : Cpu) (w : Registers) (pc : Nat)
    (m : RAM) (dst n : Nat) (bs : List UInt8) :=
  ∃ f t a, Preserved w t ∧ (∀ i, i < dst+n ∨ dst+9 ≤ i → a i = m i) ∧
    Link.AtPC text domain s f pc t a ∧ t 10 = n+bs.length ∧
    SourceOp.Borrow domain a (dst+n) bs

variable {bs : List UInt8} {b : UInt8}

theorem Output.before (run : Output text domain s t pc m dst n bs) (kept : Preserved w t) :
    Output text domain s w pc m dst n bs := by
  obtain ⟨_, _, _, saved, same, hit, count, value⟩ := run
  exact ⟨_, _, _, kept.trans saved, same, hit, count, value⟩

theorem Output.prepend
    (run : Output text domain s t pc (storeLE m 1 (dst+n) b.toNat) dst (n+1) bs)
    (kept : Preserved w t) (mapped : Mapped domain 9 dst) (small : n < 9) :
    Output text domain s w pc m dst n (b::bs) := by
  obtain ⟨f, u, r, saved, same, hit, count, value⟩ := run
  have := value.room
  refine ⟨_, _, _, kept.trans saved, fun i area => (same i (by omega)).trans
    (store_outside _ _ _ _ _ (by omega)), hit, by rw [List.length_cons]; omega,
    by rw [List.length_cons]; omega, ?_, ?_⟩
  · intro i lo hi
    rw [List.length_cons] at hi
    by_cases pos : i = dst+n
    · exact mapped i (by omega) (by omega)
    exact value.mapped i (by omega) (by omega)
  intro i y read
  cases i with
  | zero =>
    have eq : b = y := Option.some.inj read
    subst y
    exact (read_same _ _ (fun k lo hi => same k (by omega))).trans
      (read_store m 1 _ _ b.toNat_lt)
  | succ i =>
    rw [show dst+n+(i+1) = dst + (n+1) + i by omega]
    exact value.bytes i y read

theorem finish.jump {code : List Insn} (link : w 1 = address pc) (room : address pc < 2^64) :
    finish code rv w = .tail (address pc) w := by
  rw [finish, link, target_aligned room (by unfold address origin; omega), dispatch_zero]

theorem signAddress (room : dst+9 < 2^64) (small : n < 8) :
    rv.plus (dst+(n+1)) (2^64-1) = dst+n := by
  simp only [rv, add]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptEncode
