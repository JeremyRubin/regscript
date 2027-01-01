import ExecStreamDigestPair

/-! The framed callback sees the whole vector in selector order. The
  expanding table and the length words occupy distinct scratch ranges,
  both beyond the original descriptors. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

noncomputable section

open Verifier SegmentOp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel sp ptr i n p table : Nat} {svc : Link.Services} {x : Bytes} {parts : List Bytes}
  {framed : Bool}

namespace Digest

theorem loop (code : DigestCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if i ≠ n then start+451 else start+476) w m)
    (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64) (bound : n ≤ 64)
    (c : Cursor w sp i n) (count : i+parts.length = n)
    (data : Descriptors domain m (sp+192+16 * i) parts (Names sp)) :
    ∃ t a fuel, Link.AtPC text domain s fuel (start+476) t a ∧
      Preserved w t ∧ t 10 = w 10 ∧ t 14 = w 14 ∧ Writes sp i a m ∧
      Descriptors domain a (sp+1240+32 * i) (pairs parts) (Safe sp) := by
  induction parts generalizing i w m fuel with
  | nil =>
    rw [List.length_nil] at count
    rw [if_neg (by omega)] at hit
    exact ⟨w,m,fuel,hit,.refl w,rfl,rfl,fun _ _ _ => rfl,.nil⟩
  | cons x xs ih =>
    rw [List.length_cons] at count
    rw [if_pos (by omega)] at hit
    obtain ⟨p, addr, size, source, limit, ok⟩ := data 0 x rfl
    have small : i < 64 := by omega
    let a := written m (sp+1240+32 * i) (sp+3288+8 * i) p x.length
    have step := emit (x := x) code image hit stack room small c addr size
    obtain ⟨held, abi, pc, next⟩ := c.step room small x.length p
    have tail : Descriptors domain a (sp+192+16*(i+1)) xs (Names sp) := by
      rw [show sp+192+16*(i+1) = sp+192+16 * i+16 by omega]
      refine data.tail.keep (fun k lo hi => written.keep (by omega) (by omega)) ?_
      intro ptr len outside k lo hi
      unfold Names at outside
      exact written.keep (by omega) (by omega)
    obtain ⟨t, z, ticks, done, keep, table, target, same, result⟩ :=
      ih step next (by omega) tail
    refine ⟨t, z, ticks, done, held.trans keep, table.trans abi, target.trans pc, ?_, ?_⟩
    · intro k left right
      exact (same k (by omega) (by omega)).trans (written.keep (by omega) (by omega))
    have pair := written.pair stack room small source limit ok same
    rw [show sp+1240+32*(i+1) = sp+1240+32 * i+16*[ReleaseWords.word x.length,x].length by
      simp; omega] at result
    exact pair.append result

def Outside (sp : Nat) (a m : RAM) :=
  ∀ k, k < sp+1240 ∨ sp+3800 ≤ k → a k = m k

theorem frame (code : DigestCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+444) w m)
    (stack : Mapped domain 3800 sp) (room : sp+3800 < 2^64) (base : w 2 = sp)
    (count : w 18 = parts.length) (bound : parts.length ≤ 64) (size : w 11 = 8*parts.length)
    (data : Descriptors domain m (sp+192) parts (Names sp)) :
    ∃ t a fuel, Link.AtPC text domain s fuel (start+476) t a ∧
      Preserved w t ∧ t 10 = w 10 ∧ t 14 = w 14 ∧ Outside sp a m ∧
      Descriptors domain a (sp+1240) (pairs parts) (Safe sp) := by
  have empty := code.empty w
  rw [count] at empty
  by_cases none : parts.length = 0
  · rw [if_pos none] at empty
    rw [List.length_eq_zero_iff.mp none]
    exact ⟨w,m,_,hit.then_tail image (by decide) empty,.refl w,rfl,rfl,fun _ _ => rfl,.nil⟩
  rw [if_neg none] at empty
  have first := (hit.then_tail image (by decide) empty).then_tail image (by decide) (code.setup rv w)
  have begin_ : Link.AtPC text domain s (fuel+1+6)
      (if 0 ≠ parts.length then start+451 else start+476) (setupRegs rv w) m := by
    rw [if_pos (Ne.symm none)]
    exact first
  have here : Cursor (setupRegs rv w) sp 0 parts.length := by
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · change rv.plus (w 2) 200 = _
      rw [base]
      exact Nat.mod_eq_of_lt (by omega)
    · change rv.plus (w 2) 1248 = _
      rw [base]
      exact Nat.mod_eq_of_lt (by omega)
    · change rv.plus (rv.plus (w 2) 2047) 1241 = _
      rw [base, show rv.plus sp 2047 = sp+2047 from Nat.mod_eq_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    change rv.plus (rv.plus (rv.plus (w 2) 2047) 1241) (w 11) = _
    rw [base, size, show rv.plus sp 2047 = sp+2047 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (sp+2047) 1241 = sp+3288 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have fixed : Preserved w (setupRegs rv w) := by
    unfold setupRegs
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  obtain ⟨t, a, n, done, saved, table, target, same, spans⟩ :=
    loop code image begin_ stack room bound here (parts := parts) (Nat.zero_add _) data
  exact ⟨t, a, n, done, fixed.trans saved, table, target,
    fun k outside => same k (by omega) (by omega), spans⟩

end Digest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
