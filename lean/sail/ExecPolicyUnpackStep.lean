import ExecPolicyUnpackState
import ExecPolicyNumberFold

/-! One unsigned step uses either the forward or the reverse index.
  The reverse index reaches the all-ones sentinel after byte zero
  in both modes. The accumulator is a machine-word shift and OR. -/
namespace RegScript.RV64.SailProof.PolicyOp.Unpack

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 120000

open Verifier

structure Loop (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (p : Nat) (format : UInt8) (i k acc : Nat) : Prop extends Live domain v w pc m where
  price : w 10 = 1
  forward : w 11 = i
  tag : w 12 = format.toNat
  data : w 13 = p
  reverse : w 14 = k
  stop : w 15 = 2^64-1
  word : w 18 = acc.toUInt64.toNat

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {pc policy fuel p i k acc : Nat} {format b : UInt8} {xs : Bytes}

theorem Loop.idx (h : Loop domain v w pc m p format i k acc) (val : Nat) :
    Loop domain v (put w 16 val) pc m p format i k acc :=
  ⟨h.toLive.put _ _ (by decide), h.price, h.forward, h.tag, h.data, h.reverse, h.stop, h.word⟩

theorem Unsigned.pick (code : Unsigned (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+630) w m)
    (loop : Loop domain v w pc m p format i k acc) (small : i+k < 8) :
    ∃ n t, Loop domain v t pc m p format i k acc ∧
      t 16 = (if format = 1 then k else i) ∧ Link.AtPC text domain s n (policy+623) t m := by
  have test := code.index rv w
  dsimp only at test
  rw [loop.tag, loop.price, loop.reverse, show rv.plus k 0 = k from Nat.mod_eq_of_lt (by omega)] at test
  by_cases little : format = 1
  · rw [if_pos (by rw [little]; rfl)] at test
    rw [if_pos little]
    exact ⟨_, _, loop.idx k, rfl, hit.then_tail image (by decide) test⟩
  have other : format.toNat ≠ 1 := fun eq => little (UInt8.toNat_inj.mp eq)
  rw [if_neg other] at test
  rw [if_neg little]
  have next := hit.then_tail image (by decide) test
  have step := code.forward rv (put w 16 k)
  rw [show put w 16 k 11 = i from loop.forward, show rv.plus i 0 = i from Nat.mod_eq_of_lt (by omega)] at step
  exact ⟨_, _, (loop.idx k).idx i, rfl, next.then_tail image (by decide) step⟩

private theorem advanced (loop : Loop domain v w pc m p format i k acc)
    (small : i+k < 8) (b : UInt8) :
    Loop domain v (advance rv w b.toNat) pc m p format (i+1)
      (if k = 0 then 2^64-1 else k-1) (acc*256+b.toNat) := by
  have forward : rv.plus (w 11) 1 = i+1 := by
    rw [loop.forward]
    exact Nat.mod_eq_of_lt (by omega)
  have reverse : rv.plus (w 14) (2^64-1) = (if k = 0 then 2^64-1 else k-1) := by
    rw [loop.reverse]
    change (k+(2^64-1))%2^64 = _
    split <;> omega
  have word := Number.joined acc b
  rw [← loop.word] at word
  have fields (op : Alu) :
      let t := advance op w b.toNat
      Live domain v t pc m ∧ t 10 = w 10 ∧ t 11 = op.plus (w 11) 1 ∧ t 12 = w 12 ∧
      t 13 = w 13 ∧ t 14 = op.plus (w 14) (2^64-1) ∧ t 15 = w 15 ∧
      t 18 = op.join (op.left (w 18) 8) b.toNat := by
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold advance
    iterate 6 refine Live.put ?_ _ _ (by decide)
    exact loop.toLive
  obtain ⟨held, price, front, tag, ptr, back, stop, total⟩ := fields rv
  exact ⟨held, price.trans loop.price, front.trans forward, tag.trans loop.tag, ptr.trans loop.data,
    back.trans reverse, stop.trans loop.stop, total.trans word⟩

theorem Unsigned.readByte (code : Unsigned (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+623) w m)
    (loop : Loop domain v w pc m p format i k acc) (small : i+k < 8)
    (value : SourceOp.Borrow domain m p xs) (found : xs[w 16]? = some b) :
    ∃ n t, Loop domain v t pc m p format (i+1)
        (if k = 0 then 2^64-1 else k-1) (acc*256+b.toNat) ∧
      Link.AtPC text domain s n (if k = 0 then policy+1235 else policy+630) t m := by
  have := value.room
  have := (List.getElem?_eq_some_iff.mp found).choose
  have step := advanced loop small b
  refine ⟨fuel+7, _, step, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.byte, loop.data,
    show rv.plus p (w 16) = p+w 16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (p+w 16) 0 = p+w 16 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => value.mapped j (by omega) (by omega))
    (value.bytes _ _ found) ?_
  dsimp only
  rw [loop.stop, step.reverse]
  by_cases last : k = 0
  · rw [if_pos last, if_pos last, if_pos rfl]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg last, if_neg last, if_neg (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Unpack
