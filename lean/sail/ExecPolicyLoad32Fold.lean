import ExecPolicyLoad32Code
import ExecPolicyNumberFold
import RegScript.SLHFields

/-! The pointer at a1 is one byte before the borrowed span.
  It is compared but never dereferenced. Each iteration consumes
  the final byte of the remaining prefix. -/
namespace RegScript.RV64.SailProof.PolicyOp.Load32

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM} {text : List Nat}
  {pc policy take fuel p pos left : Nat} {work : Work} {stream : List UInt8}

private theorem lastByte {b : UInt8} {xs : List UInt8}
    (span : SourceOp.Borrow domain m p (b::xs).reverse) :
    SourceOp.Borrow domain m p xs.reverse ∧ Mapped domain 1 (p+xs.length) ∧
      readLE m 1 (p+xs.length) = b.toNat := by
  rw [List.reverse_cons] at span
  have := span.room
  simp only [List.length_append, List.length_reverse, List.length_singleton] at this
  have mapped (i : Nat) (lo : p ≤ i) (hi : i < p+xs.length+1) : domain i :=
    span.mapped i lo (by simp only [List.length_append, List.length_reverse,
      List.length_singleton]; omega)
  refine ⟨⟨by rw [List.length_reverse]; omega, fun i lo hi => mapped i lo
      (by rw [List.length_reverse] at hi; omega), ?_⟩,
    fun i lo hi => mapped i (by omega) hi, span.bytes _ _ ?_⟩
  · intro i x eq
    have bound := (List.getElem?_eq_some_iff.mp eq).choose
    exact span.bytes _ _ (by rw [List.getElem?_append_left bound, eq])
  rw [List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
  rfl

private def Decoded (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc policy : Nat) (m : RAM) (x : UInt64) :=
  ∃ n t, Active domain v t pc m ∧ t 10 = x.toNat ∧ Link.AtPC text domain s n (policy+679) t m

private theorem decoded {x : UInt64} (h : Active domain v w pc m) (y : w 10 = x.toNat)
    (done : Link.AtPC text domain s fuel (policy+679) w m) :
    Decoded text domain s v pc policy m x := ⟨_,_,h,y,done⟩

private theorem prev {n : Nat} (pos : n ≠ 0) (fits : n < 2^64) :
    rv.plus n (2^64-1) = n-1 := by
  simp only [rv, add]
  omega

private theorem Code.step {b : UInt8}
    (code : Code (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+61) w m)
    (ptr : w 12 = p) (bound : p < 2^64) (mapped : Mapped domain 1 p)
    (read : readLE m 1 p = b.toNat) :
    let u := advance rv w b.toNat
    Link.AtPC text domain s (fuel+5)
      (if u 12 ≠ w 11 then policy+61 else policy+66) u m := by
  let u := advance rv w b.toNat
  apply hit.then_segment image (by decide)
  rw [code.byte, ptr, show rv.plus p 0 = p from Nat.mod_eq_of_lt bound]
  refine Link.Reaches.load mapped read ?_
  change Link.Reaches domain (if u 12 ≠ w 11 then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem kept (op : Alu) (b : UInt8) (active : Active domain v w pc m) :
    Active domain v (advance op w b.toNat) pc m := by
  apply active.keep _ fun _ _ _ => rfl
  unfold advance
  iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem fields (op : Alu) (w : Registers) (n : Nat) :
    advance op w n 12 = op.plus (w 12) (2^64-1) ∧ advance op w n 11 = w 11 ∧
      advance op w n 10 = op.join (op.left (w 10) 8) n := ⟨rfl,rfl,rfl⟩

private theorem Code.advance {b : UInt8} {xs : List UInt8} {acc : Nat}
    (code : Code (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+61) w m)
    (active : Active domain v w pc m) (span : SourceOp.Borrow domain m p (b::xs).reverse)
    (positive : p ≠ 0) (ptr : w 12 = p+xs.length)
    (word : w 10 = acc.toUInt64.toNat) :
    ∃ u, Active domain v u pc m ∧ u 12 = w 12-1 ∧ u 11 = w 11 ∧
      u 10 = (acc*256+b.toNat).toUInt64.toNat ∧ Link.AtPC text domain s (fuel+5)
        (if u 12 ≠ w 11 then policy+61 else policy+66) u m := by
    have := span.room
    rw [List.length_reverse, List.length_cons] at this
    obtain ⟨_, mapped, read⟩ := lastByte span
    have step := code.step image hit ptr (by omega) mapped read
    have f := fields rv w b.toNat
    refine ⟨_, kept rv b active, f.1.trans (prev (by omega) (by omega)), f.2.1, ?_, step⟩
    rw [f.2.2, word]
    exact Number.joined acc b

private theorem Code.loop {b : UInt8} {xs : List UInt8} {acc : Nat}
    (code : Code (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+61) w m)
    (active : Active domain v w pc m) (span : SourceOp.Borrow domain m p (b::xs).reverse)
    (positive : p ≠ 0) (stop : w 11 = p-1) (ptr : w 12 = p+xs.length)
    (word : w 10 = acc.toUInt64.toNat) :
    Decoded text domain s v pc policy m
      ((b::xs).foldl (fun k d => k*256+d.toNat) acc).toUInt64 := by
  induction xs generalizing b w acc fuel with
  | _ =>
    obtain ⟨u,live,next,same,value,step⟩ := code.advance image hit active span positive ptr word
    have rest := (lastByte span).1
    first
    | rw [List.length_nil] at ptr
      rw [if_neg (by omega)] at step
      have done := step.then_tail image (k := 1) (v := u) (dest := policy+679)
        (by decide) (code.jump u)
      exact decoded live value done
    | rename_i c cs ih
      rw [List.length_cons] at ptr
      rw [if_pos (by omega)] at step
      exact ih step live rest (same.trans stop) (by omega) value

private theorem Code.beginLoop (code : Code (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+55) w m)
    (active : Active domain v w pc m) (positive : p ≠ 0)
    (pointer : readLE m 8 (base v+16) = p) (size : readLE m 8 (base v+24) = 4)
    (room : p+4 < 2^64) :
    ∃ u, Active domain v u pc m ∧ u 11 = p-1 ∧ u 12 = p+3 ∧ u 10 = 0 ∧
      Link.AtPC text domain s (fuel+2+4) (policy+61) u m := by
  have := active.stack.top
  have := active.stack.fits 2
  let t := put w 12 4
  have live : Active domain v t pc m := active.keep (.put_reg _ _ _ rfl) fun _ _ _ => rfl
  have checked : Link.AtPC text domain s (fuel+2) (policy+57) t m := by
    apply hit.then_segment image (by decide)
    rw [code.size, active.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) size ?_
    rw [if_neg (by decide)]
    exact Link.Reaches.tail _ _ _ _
  let u := init rv t p
  have start : Link.AtPC text domain s (fuel+2+4) (policy+61) u m := by
    apply checked.then_segment image (by decide)
    rw [code.pointer, live.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) pointer
      (Link.Reaches.tail _ _ _ _)
  have held : Active domain v u pc m := by
    apply live.keep _ fun _ _ _ => rfl
    unfold u init
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have initRegs (op : Alu) : init op t p 11 = op.plus p (2^64-1) ∧
      init op t p 12 = op.plus (op.plus p (2^64-1)) 4 ∧
      init op t p 10 = op.plus 0 0 := ⟨rfl,rfl,rfl⟩
  have back := prev positive (by omega)
  refine ⟨u, held, (initRegs rv).1.trans back, ?_, (initRegs rv).2.2, start⟩
  unfold u
  rw [(initRegs rv).2.1, back]
  exact (Nat.mod_eq_of_lt (show p-1+4 < 2^64 by omega)).trans (by omega)

theorem Code.decode (code : Code (loadLinked text 0) policy take) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+55) w m)
    (active : Active domain v w pc m) (positive : p ≠ 0)
    (pointer : readLE m 8 (base v+16) = p) (size : readLE m 8 (base v+24) = 4)
    (span : SourceOp.Borrow domain m p stream) (width : stream.length = 4) :
    ∃ n t, Active domain v t pc m ∧ t 10 = VM.unsigned stream.reverse ∧
      Link.AtPC text domain s n (policy+679) t m := by
  obtain ⟨u, held, stop, ptr, zero, start⟩ := code.beginLoop image hit active positive
    pointer size (by rw [← width]; exact span.room)
  have small : (VM.unsigned stream.reverse).toUInt64.toNat = VM.unsigned stream.reverse := by
    have bound := VM.unsigned_lt stream.reverse
    rw [List.length_reverse, width] at bound
    exact Nat.mod_eq_of_lt (show VM.unsigned stream.reverse < 2^64 by omega)
  rw [← small]
  have reverse : SourceOp.Borrow domain m p stream.reverse.reverse := by simpa using span
  have len : stream.reverse.length = 4 := by rw [List.length_reverse, width]
  generalize eq : stream.reverse = xs at reverse len ⊢
  cases xs with
  | nil => rw [List.length_nil] at len; omega
  | cons b xs =>
    rw [List.length_cons] at len
    exact code.loop (acc := 0) image start held reverse positive stop (by omega) zero

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Load32
