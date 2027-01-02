import ExecPolicyPackWordCode
import ExecPolicyPackGather

/-! The three shift groups form a 24-bit prefix followed by
  two pairs and one byte. The format register remains untouched. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy helper fuel p n j k : Nat} {work : Work} {xs out : Bytes}
  {x : UInt64} {format : UInt8}

private theorem gather.value (w : Registers) (p : Nat) (a b c d e f g h : UInt8) :
    gather rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat 11 =
      VM.unsigned [a,b,c,d,e,f,g,h] := by
  have fields (op : Alu) :
      let u := gather op w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      let abc := op.join (op.join (op.left b.toNat 8) (op.left a.toNat 16)) c.toNat
      let de := op.join (op.left d.toNat 24) (op.left e.toNat 16)
      let fg := op.join (op.left f.toNat 8) g.toNat
      u 11 = op.join (op.left (op.join fg (op.join (op.left abc 32) de)) 8) h.toNat := rfl
  exact (fields rv).trans (octets.assemble a b c d e f g h)

theorem WordCode.read (code : WordCode (loadLinked text 0) policy helper)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+784) w m)
    (active : Active domain v w pc m) (span : Pair.Span domain v m 16 p xs) :
    if xs.length ≠ 8 then Answer text domain s v pc m false
    else ∃ t, Active domain v t pc m ∧ t 11 = (VM.unsigned xs.reverse).toUInt64.toNat ∧ t 12 = w 12 ∧
      Link.AtPC text domain s (fuel+3+23) (policy+810) t m := by
  have := active.stack.top
  have := active.stack.fits 2
  let u := put (put w 10 xs.length) 11 8
  have live : Active domain v u pc m :=
    active.keep (Preserved.trans (.put_reg _ _ _ rfl) (.put_reg _ _ _ rfl)) (fun _ _ _ => rfl)
  have next : Link.AtPC text domain s (fuel+3)
      (if xs.length ≠ 8 then policy+885 else policy+787) u m := by
    apply hit.then_segment image (by decide)
    rw [code.size, active.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rw [if_pos (by assumption)] at next
    exact live.toFrame.abort layout image next
  rename_i valid
  rw [if_neg valid] at next
  have len : xs.length = 8 := by omega
  have bound : VM.unsigned xs.reverse < 2^64 := by
    have claim := VM.unsigned_lt xs.reverse
    rw [List.length_reverse, len] at claim
    exact claim
  rw [show (VM.unsigned xs.reverse).toUInt64.toNat = VM.unsigned xs.reverse from Nat.mod_eq_of_lt bound]
  obtain ⟨h,g,f,e,d,c,b,a,rfl⟩ := octets.split len
  have fields (op : Alu) (p a b c d e f g h : Nat) :
      Active domain v (gather op u p a b c d e f g h) pc m ∧
        gather op u p a b c d e f g h 12 = w 12 := by
    refine ⟨live.keep ?_ (fun _ _ _ => rfl), rfl⟩
    unfold gather
    iterate 22 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  obtain ⟨held, format⟩ :=
    fields rv p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
  refine ⟨_, held, gather.value _ _ _ _ _ _ _ _ _ _, format, ?_⟩
  apply next.then_segment image (by decide)
  rw [code.word]
  exact octets.reaches live.toFrame span (by decide) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
