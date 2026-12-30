import ExecPolicyPackCompactCode

/-! Both pack instructions read one eight-byte operand in increasing
  address order. Their shift schedules differ. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc policy fuel p n k : Nat} {work : Work} {xs : Bytes}

theorem octets.split (len : xs.length = 8) :
    ∃ a b c d e f g h : UInt8, xs = [a,b,c,d,e,f,g,h] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h,t⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  subst t
  exact ⟨a,b,c,d,e,f,g,h,rfl⟩

theorem octets.reaches {slot : Nat} {a b c d e f g h : UInt8} {exit : Link.Exit}
    {next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace}
    (active : Active domain v w pc m) (span : Pair.Span domain v m slot p [a,b,c,d,e,f,g,h])
    (inside : slot+8 ≤ 640)
    (done : Link.Reaches domain
      (next p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat) m exit) :
    Link.Reaches domain (octets rv (w 2) slot next) m exit := by
  have := active.stack.top
  have := active.stack.fits 2
  have room : p+8 < 2^64 := span.value.room
  have mapped (i : Nat) (ok : i < 8) : Mapped domain 1 (p + i) :=
    fun j lo hi => span.value.mapped j (by omega)
      (by simp only [List.length_cons,List.length_nil]; omega)
  have offset (i : Nat) (ok : i < 8) : rv.plus p i = p + i := Nat.mod_eq_of_lt (by omega)
  unfold octets
  rw [active.sp, show rv.plus (base v) slot = base v+slot from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => active.stack.mapped i (by omega) (by omega)) span.pointer ?_
  rw [offset 0 (by decide)]
  refine Link.Reaches.load (mapped 0 (by decide)) (span.value.bytes 0 a rfl) ?_
  rw [offset 1 (by decide)]
  refine Link.Reaches.load (mapped 1 (by decide)) (span.value.bytes 1 b rfl) ?_
  rw [offset 2 (by decide)]
  refine Link.Reaches.load (mapped 2 (by decide)) (span.value.bytes 2 c rfl) ?_
  rw [offset 3 (by decide)]
  refine Link.Reaches.load (mapped 3 (by decide)) (span.value.bytes 3 d rfl) ?_
  rw [offset 4 (by decide)]
  refine Link.Reaches.load (mapped 4 (by decide)) (span.value.bytes 4 e rfl) ?_
  rw [offset 5 (by decide)]
  refine Link.Reaches.load (mapped 5 (by decide)) (span.value.bytes 5 f rfl) ?_
  rw [offset 6 (by decide)]
  refine Link.Reaches.load (mapped 6 (by decide)) (span.value.bytes 6 g rfl) ?_
  rw [offset 7 (by decide)]
  refine Link.Reaches.load (mapped 7 (by decide)) (span.value.bytes 7 h rfl) ?_
  exact done

theorem octets.shift {x k : Nat} (bound : x * 2^k < 2^64) :
    rv.left x k = x * 2^k := by
  change (x <<< k) % 2^64 = _
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt bound]

theorem octets.join {a b k : Nat} (small : b < 2^k) :
    rv.join (a * 2^k) b = a * 2^k + b := by
  change (a * 2^k ||| b) = _
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt small]

theorem octets.unsigned (a b c d e f g h : UInt8) :
    VM.unsigned [a,b,c,d,e,f,g,h] =
      ((((((a.toNat*256+b.toNat)*256+c.toNat)*256+d.toNat)*256+e.toNat)*256+
        f.toNat)*256+g.toNat)*256+h.toNat := by
  simp only [VM.unsigned, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
