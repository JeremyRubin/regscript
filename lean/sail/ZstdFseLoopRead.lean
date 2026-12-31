import ZstdFseLoopState
import ZstdFseField
import ZstdFseValue
import ZstdFseValueVerifier

/-! Execute one live field up to the store. The count and the remaining
    mass have not changed at this point. The optional extra bit can
    cause a distinct short-input exit after a successful low field. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {w t r u : Registers} {m a : RAM} {fuel : Nat}

theorem FieldReady.input (field : FieldReady t a r) (h : LoopState domain w m t a (t 13))
    (live : 0 < t 19) : ValueInput r := by
  have rem : r 19 = t 19 := by apply field.kept <;> decide
  have := field.next
  have := field.left
  have := field.size
  have := h.fits
  refine ⟨by rw [rem,field.width],field.low,field.high,field.enough,field.tight,
    field.fits,by rwa [rem],by rw [rem]; exact h.small,?_,?_,?_,by omega,by omega⟩
  · exact Eq.trans (by apply field.kept <;> decide) h.masks.two
  · exact Eq.trans (by apply field.kept <;> decide) h.one
  · exact Eq.trans (by apply field.kept <;> decide) h.minusOne

theorem FieldReady.join (field : FieldReady t a r) (kept : ValueKept r u) : LoopReadKept t u :=
  fun i x b c d e f g j k =>
    (kept i x b c d f j k).trans (field.kept i x b c d e f g k)

theorem LoopState.afterValue (h : LoopState domain w m t a (t 13)) (field : FieldReady t a r)
    (input : ValueInput r) (valid : ¬ValueShort r) (out : ValueReady r a u) :
    LoopState domain w m u a (u 13) := by
  have := field.size
  have := field.left
  have := field.next
  have := h.fits
  have bytes : valueBytes r ≤ r 9 := by
    unfold valueBytes
    split
    · next need =>
      have : r 9 ≠ 0 := fun eq => valid ⟨need,.inl eq⟩
      omega
    omega
  have small : r 24 + valueBytes r < 2^64 := by omega
  obtain ⟨cached,bits⟩ := out.reservoir input
  apply h.afterRead (n := fieldBytes t + valueBytes r) (field.join out.kept) _ _ (by omega) bits cached
  · rw [out.pointer,Nat.mod_eq_of_lt small,field.next,Nat.add_assoc]
  rw [out.remaining,field.left,Nat.sub_sub]

structure Frequency (t : Registers) (a : RAM) (r u : Registers) : Prop where
  field : FieldReady t a r
  input : ValueInput r
  valid : ¬ValueShort r
  out : ValueReady r a u

theorem Frequency.kept (f : Frequency t a r u) : LoopReadKept t u := f.field.join f.out.kept

theorem Frequency.low (f : Frequency t a r u) : valueLow r < ZstdFse.radix (t 19) := by
  have rem : r 19 = t 19 := by apply f.field.kept <;> decide
  rw [← rem]
  exact f.input.lowFits

theorem Frequency.value (f : Frequency t a r u) :
    u 23 = ZstdFse.readCount (t 19) (valueLow r) (valueExtra r a) := by
  have rem : r 19 = t 19 := by apply f.field.kept <;> decide
  rw [f.out.value,rem]

def ReadFault (t : Registers) (a : RAM) :=
  FieldShort t ∨ ∃ r, FieldReady t a r ∧ ValueInput r ∧ ValueShort r

theorem LoopState.read (h : LoopState domain w m t a (t 13)) (live : 0 < t 19)
    (hit : Link.AtPC text domain s fuel (ZstdPC.readFse+68) t a) :
    ∃ n pc u, n ≤ 84 ∧ Link.AtPC text domain s (fuel+n) (ZstdPC.readFse+pc) u a ∧
      (((pc = 20 ∨ pc = 21 ∧ u 11 = 0) ∧ Fixed w u ∧ ReadFault t a) ∨
        (pc = 152 ∧ LoopState domain w m u a (u 13) ∧ ∃ r, Frequency t a r u)) := by
  obtain ⟨j,r,bj,check⟩ := zstdFseField hit h.masks live h.small h.pos h.fits h.mapped h.cached h.bits
  by_cases short : FieldShort t
  · rw [if_pos short] at check
    exact ⟨j,20,r,by omega,check.2,.inl ⟨.inl rfl,h.fixed.afterRead
      (fun i _ b _ _ e f g _ _ => check.1 i b e f g),.inl short⟩⟩
  rw [if_neg short] at check
  obtain ⟨field,ready⟩ := check
  have input := field.input h live
  have cover : NeedsByte r → r 9 ≠ 0 → r 24 ≠ 0 → Mapped domain 1 (r 24) := by
    intro _ nonempty _ i lo hi
    have := field.next
    have := field.left
    exact h.mapped i (by omega) (by omega)
  obtain ⟨k,u,bk,out,done⟩ := zstd_fse_value.run verifier_image ready input cover
  by_cases missing : ValueShort r
  · rw [if_pos missing] at out done
    exact ⟨j+k,21,u,by omega,by rw [← Nat.add_assoc]; exact done,
      .inl ⟨.inr ⟨rfl,out.zero⟩,h.fixed.afterRead (field.join out.kept),
        .inr ⟨r,field,input,missing⟩⟩⟩
  rw [if_neg missing] at out done
  exact ⟨j+k,152,u,by omega,by rw [← Nat.add_assoc]; exact done,
    .inr ⟨rfl,h.afterValue field input missing out,r,field,input,missing,out⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
