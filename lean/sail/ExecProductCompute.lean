import ExecProductSource
import ExecProductMulAccumulate

/-! Both product instructions resolve the multiplicands before any
  write. Only MULADD continues through the two additional reads. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc product fuel site byte source p len : Nat}
  {sel kind : UInt8} {bs : Bytes} {arg : Operand} {x : Option Bytes}
variable {l r c d : UInt8} {value : UInt8 → Option UInt64} {rest : Bytes}
  {first second : UInt64}

def ReadNumber (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc product p len : Nat) (m : RAM) (value : UInt8 → Option UInt64) :=
  ∀ (arg : Operand) (sel : UInt8) (bs : Bytes) {a w n},
    Updates v a m → Context domain v w pc a → OperandReader (v 11) p len a (sel::bs) →
    Link.AtPC text domain s n (product+arg.start) w a →
    ∃ z, Updates v z m ∧
      match value sel with
      | none => PolicyOp.Answer text domain s v pc z false
      | some x => ∃ k t, Context domain v t pc z ∧
        (arg.reg ≠ 19 → t 19 = w 19) ∧ t 20 = w 20 ∧ (arg.reg ≠ 21 → t 21 = w 21) ∧
        t arg.reg = x.toNat ∧ OperandReader (v 11) p len z bs ∧
        Link.AtPC text domain s k (product+arg.done) t z

def Computed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc product p len : Nat) (m : RAM) (rest : Bytes) (total : Option Nat) :=
  ∃ z, Updates v z m ∧
    match total with
    | none => PolicyOp.Answer text domain s v pc z false
    | some n => ∃ k t, Context domain v t pc z ∧
      t 20 = n%2^64 ∧ t 21 = n/2^64 ∧ OperandReader (v 11) p len z rest ∧
      Link.AtPC text domain s k (product+282) t z

private theorem Context.arithmetic (live : Context domain v w pc m)
    (same : ∀ i, (i < 10 ∨ 15 < i) → i ≠ 20 → i ≠ 21 → t i = w i) :
    Context domain v t pc m := by
  refine ⟨⟨live.stack, (same 2 (by decide) (by decide) (by decide)).trans live.sp,
    ?_, live.stored⟩, (same 9 (by decide) (by decide) (by decide)).trans live.machine,
    (same 8 (by decide) (by decide) (by decide)).trans live.dest,
    (same 18 (by decide) (by decide) (by decide)).trans live.reader⟩
  intro i quiet ne out
  have fixed := live.fixed i quiet ne out
  simp [volatile] at quiet
  simp [slots] at out
  exact (same i (by omega) (by omega) (by omega)).trans fixed

private theorem AccumulateCode.addends (code : AccumulateCode (loadLinked text 0) product)
    (image : Link.Image text) (read : ReadNumber text domain s v pc product p len m value)
    (writes : Updates v a m) (live : Context domain v w pc a)
    (lo : w 20 = first.toNat * second.toNat % 2^64)
    (hi : w 21 = first.toNat * second.toNat / 2^64)
    (input : OperandReader (v 11) p len a (c::d::rest))
    (hit : Link.AtPC text domain s fuel (product+168) w a) :
    Computed text domain s v pc product p len m rest
      ((value c).bind fun z => (value d).bind fun u =>
        some (first.toNat * second.toNat + z.toNat + u.toNat)) := by
  obtain ⟨a₁, same₁, add1⟩ := read .add1 c _ writes live input hit
  cases x : value c <;> rw [x] at add1
  · exact ⟨_, same₁, add1⟩
  obtain ⟨_, _, ctx, _, low, high, cval, cursor, next⟩ := add1
  obtain ⟨a₂, same₂, add2⟩ := read .add2 d _ same₁ ctx cursor next
  cases y : value d <;> rw [y] at add2
  · exact ⟨_, same₂, add2⟩
  obtain ⟨_, _, frame, carry, below, above, dval, tail, step⟩ := add2
  obtain ⟨t, held, left, right, done⟩ := code.run image step (below.trans (low.trans lo))
    ((above (by decide)).trans ((high (by decide)).trans hi)) ((carry (by decide)).trans cval) dval
  exact ⟨_, same₂, _, t, frame.arithmetic (fun i h => held i (by omega) (by omega)), left, right, tail, done⟩

def inputs (kind c d : UInt8) (rest : Bytes) := if kind = 12 then c::d::rest else rest

def total (value : UInt8 → Option UInt64) (kind l r c d : UInt8) : Option Nat :=
  (value l).bind fun x => (value r).bind fun y =>
    if kind = 12 then (value c).bind fun z => (value d).bind fun u =>
      some (x.toNat*y.toNat+z.toNat+u.toNat)
    else some (x.toNat*y.toNat)

theorem ProductCode.compute (code : ProductCode (loadLinked text 0) product)
    (carry : AccumulateCode (loadLinked text 0) product) (image : Link.Image text)
    (read : ReadNumber text domain s v pc product p len m value)
    (active : Active domain v w pc m) (op : v 12 = kind.toNat)
    (input : OperandReader (v 11) p len m (l::r::inputs kind c d rest))
    (hit : Link.AtPC text domain s fuel (product+38) w m) :
    Computed text domain s v pc product p len m rest (total value kind l r c d) := by
  have live : Context domain v w pc m :=
    ⟨active.toFrame, active.machine, active.dest, active.reader⟩
  unfold total
  obtain ⟨_, first, left⟩ := read .left l _ (fun _ _ _ => rfl) live input hit
  cases x : value l <;> rw [x] at left
  · exact ⟨_, first, left⟩
  obtain ⟨_, _, ctx, mode, _, _, lval, cursor, next⟩ := left
  obtain ⟨_, second, right⟩ := read .right r _ first ctx cursor next
  cases y : value r <;> rw [y] at right
  · exact ⟨_, second, right⟩
  obtain ⟨_, _, frame, saved, _, kept, rval, tail, step⟩ := right
  obtain ⟨t, held, lo, hi, done⟩ := code.run image step ((kept (by decide)).trans lval) rval
  rw [saved (by decide), mode (by decide), active.kind, op] at done
  rw [Option.bind_some, Option.bind_some]
  unfold inputs at tail
  by_cases extra : kind = 12
  · rw [if_pos extra] at tail ⊢
    rw [if_pos (by rw [extra]; rfl)] at done
    exact carry.addends image read second (frame.arithmetic held) lo hi tail done
  rw [if_neg extra] at tail ⊢
  rw [if_neg (show kind.toNat ≠ 12 from fun eq => extra (UInt8.toNat_inj.mp eq))] at done
  exact ⟨_, second, _, t, frame.arithmetic held, lo, hi, tail, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
