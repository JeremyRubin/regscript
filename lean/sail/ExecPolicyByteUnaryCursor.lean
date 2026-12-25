import ExecPolicyByteUnaryCode

/-! Both input cursors identify a byte of the original span
  until the final iteration. The reverse pointer can wrap after
  reading address zero, at which point no further read occurs. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

namespace UnaryPath

variable {domain : Nat → Prop} {v w : Registers} {pc i n len : Nat} {m : RAM}
  {rev : Bool} {xs : Bytes}

def kind (rev : Bool) : Kind := if rev then .reverse else .invert
def index (rev : Bool) (len n : Nat) := if rev then len-1-n else n

theorem length (rev : Bool) (xs : Bytes) :
    ((kind rev).output xs []).length = xs.length := by
  cases rev <;> simp [kind, Kind.output]

theorem expected (rev : Bool) (pos : n < xs.length) :
    ∃ x y : UInt8, xs[index rev xs.length n]? = some x ∧
      ((kind rev).output xs [])[n]? = some y ∧ rv.byte (value rev rv x.toNat) = y.toNat := by
  have bound : index rev xs.length n < xs.length := by unfold index; split <;> omega
  let x := xs[index rev xs.length n]
  have item : xs[index rev xs.length n]? = some x := List.getElem?_eq_getElem bound
  refine ⟨x, byteAt (kind rev).code x 0, item, ?_, ?_⟩
  · rw [output_byte _ _ _ _ (by rw [length]; exact pos)]
    have eq : (if kind rev = .reverse then xs.length-1-n else n) = index rev xs.length n := by
      cases rev <;> rfl
    rw [eq, item]
    simp
  cases rev
  · change (x.toNat ^^^ (2^64-1)) % 2^8 = (x ^^^ 255).toNat
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt x.toNat_lt, UInt8.toNat_xor]
    rfl
  exact Nat.mod_eq_of_lt x.toNat_lt

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (rev : Bool) (i len n : Nat) : Prop where
  live : Active domain v w pc m
  dstPtr : w (dst rev) = base v+16+n
  limit : w 12 = base v+16+len
  size : w 13 = len
  srcPtr : n < len → w (src rev) = i + index rev len n

theorem Cursor.start (rev : Bool) (active : Active domain v w pc m)
    (size : w 13 = len) (bound : len ≤ 520) (room : i+len < 2^64) (pos : 0 < len) :
    Cursor domain v (UnaryPath.start rev rv w i) pc m rev i len 0 := by
  have := active.stack.top
  have := active.stack.fits 2
  have out : rv.plus (w 2) 16 = base v+16 := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have top : rv.plus (rv.plus (w 2) 16) (w 13) = base v+16+len := by
    rw [out, size]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Preserved w (UnaryPath.start rev rv w i) := by
    cases rev <;> simp only [UnaryPath.start, src, dst, Bool.false_eq_true, ↓reduceIte]
    · iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨active.keep held (fun _ _ _ => rfl), ?_, ?_, ?_, ?_⟩
  · cases rev <;> exact out
  · cases rev <;> exact top
  · cases rev <;> exact size
  intro _
  cases rev
  · rfl
  simp only [UnaryPath.start, src, dst, index, put, ↓reduceIte,
    show (11 : Nat) ≠ 12 by decide, size]
  simp only [rv, add]
  omega

theorem Cursor.advance (cur : Cursor domain v w pc m rev i len n)
    (valid : n < len) (bound : len ≤ 520) (room : i+len < 2^64) (b : Nat) :
    Cursor domain v (UnaryPath.advance rev rv w b) pc m rev i len (n+1) := by
  have := cur.live.stack.top
  have := cur.live.stack.fits 2
  have next : rv.plus (w (dst rev)) 1 = base v+16+(n+1) := by
    rw [cur.dstPtr, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have held : Preserved w (UnaryPath.advance rev rv w b) := by
    cases rev <;> simp only [UnaryPath.advance, src, dst, Bool.false_eq_true, ↓reduceIte]
    · iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨cur.live.keep held (fun _ _ _ => rfl), ?_, ?_, ?_, ?_⟩
  · cases rev <;> exact next
  · cases rev <;> exact cur.limit
  · cases rev <;> exact cur.size
  intro more
  have old := cur.srcPtr valid
  cases rev
  · change rv.plus (w (src false)) 1 = i+(n+1)
    rw [old]
    change rv.plus (i+n) 1 = i+(n+1)
    rw [← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [UnaryPath.advance, put, ↓reduceIte, old]
  simp only [index, ↓reduceIte, rv, add]
  omega

end UnaryPath

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
