import ExecPolicyPackCompactBytes
import RegScript.SLHFields

/-! The unrolled shifts also preserve the prefixes used for the
  16-bit and 32-bit threshold tests and the low payload byte. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}

private theorem merge (x : Nat) (y z : UInt8) (bound : x < 2^48) :
    let pair := rv.join (rv.left x 16) (rv.left y.toNat 8)
    pair = (x*256+y.toNat)*256 ∧ rv.join pair z.toNat = (x*256+y.toNat)*256+z.toNat := by
  have := y.toNat_lt
  have part : rv.join (rv.left x 16) (rv.left y.toNat 8) = (x*256+y.toNat)*256 := by
    rw [octets.shift (by omega), octets.shift (by omega),
        octets.join (k := 16) (by omega)]
    omega
  dsimp only
  refine ⟨part, ?_⟩
  rw [part]
  exact octets.join (k := 8) z.toNat_lt

def Word (w : Registers) (n : Nat) :=
  w 10 = n ∧ w 11 = n - n%256 ∧ (w 12 = 0 ↔ n < 65536) ∧ w 13 = n%256 ∧
    (w 14 = 0 ↔ n < 4294967296)

private theorem assemble.word (w : Registers) (p : Nat) (a b c d e f g h : UInt8) :
    Word (assemble rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat)
      (VM.unsigned [a,b,c,d,e,f,g,h]) := by
  have fields (op : Alu) :
      let u := assemble op w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
      let abc := op.join (op.join (op.left b.toNat 8) (op.left a.toNat 16)) c.toNat
      let abcd := op.join (op.left abc 16) (op.left d.toNat 8)
      let abcde := op.join abcd e.toNat
      let abcdef := op.join (op.left abcde 16) (op.left f.toNat 8)
      let abcdefg := op.join abcdef g.toNat
      let high := op.left abcdefg 8
      u 10 = op.join high h.toNat ∧ u 11 = high ∧ u 12 = abcdef ∧
        u 13 = h.toNat ∧ u 14 = abcd := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have := h.toNat_lt
  let abc := (a.toNat*256+b.toNat)*256+c.toNat
  let abcde := (abc*256+d.toNat)*256+e.toNat
  let abcdefg := (abcde*256+f.toNat)*256+g.toNat
  have first := (merge a.toNat b c (by omega)).2
  have flip : rv.join (rv.left b.toNat 8) (rv.left a.toNat 16) =
      rv.join (rv.left a.toNat 16) (rv.left b.toNat 8) := Nat.or_comm _ _
  have mid := merge abc d e (by unfold abc; omega)
  have last := merge abcde f g (by unfold abcde abc; omega)
  have top : rv.left abcdefg 8 = abcdefg*256 :=
    octets.shift (k := 8) (by unfold abcdefg abcde abc; omega)
  obtain ⟨value,high,low,tail,head⟩ := fields rv
  unfold Word
  rw [value, high, low, tail, head, flip, first, mid.2, mid.1, last.2, last.1, top,
    octets.join (k := 8) h.toNat_lt, octets.unsigned]
  unfold abcdefg abcde abc
  omega

theorem Code.assemble (code : Code (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+232) w m) (active : Active domain v w pc m)
    (span : Pair.Span domain v m 16 p xs) (len : xs.length = 8) :
    ∃ u, Active domain v u pc m ∧ Word u (VM.unsigned xs.reverse) ∧
      Link.AtPC text domain s (fuel+23) (policy+255) u m := by
  obtain ⟨h,g,f,e,d,c,b,a,rfl⟩ := octets.split len
  let u := Pack.assemble rv w p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat
  have held (op : Alu) (p a b c d e f g h : Nat) :
      Active domain v (Pack.assemble op w p a b c d e f g h) pc m := by
    apply active.keep _ fun _ _ _ => rfl
    unfold Pack.assemble
    iterate 22 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  refine ⟨u, held _ _ _ _ _ _ _ _ _ _, Pack.assemble.word _ _ _ _ _ _ _ _ _ _, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.word]
  exact octets.reaches active.toFrame span (by decide) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
