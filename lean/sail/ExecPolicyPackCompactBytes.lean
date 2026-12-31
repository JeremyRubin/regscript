import ExecPolicyPackCompactCode

/-! The three linked load schedules all recover the same little-endian
  register word. Every address lies within the borrowed span. -/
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

theorem octets.load {sp : Nat} {order : LoadOrder} {slot : Nat} {a b c d e f g h : UInt8} {exit : Link.Exit}
    {next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace}
    (top : sp+slot < 2^64) (slotMap : Mapped domain 8 (sp+slot))
    (pointer : readLE m 8 (sp+slot) = p)
    (value : SourceOp.Borrow domain m p [h,g,f,e,d,c,b,a])
    (done : Link.Reaches domain
      (next p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat) m exit) :
    Link.Reaches domain (octets order rv sp slot next) m exit := by
  have room : p+8 < 2^64 := value.room
  have mapped (i : Nat) (ok : i < 8) : Mapped domain 1 (p + i) :=
    fun j lo hi => value.mapped j (by omega)
      (by simp only [List.length_cons,List.length_nil]; omega)
  have offset (i : Nat) (ok : i < 8) : rv.plus p i = p + i := Nat.mod_eq_of_lt (by omega)
  unfold octets
  rw [show rv.plus sp slot = sp+slot from Nat.mod_eq_of_lt top]
  refine Link.Reaches.load slotMap pointer ?_
  have read (i : Nat) (b' : UInt8) (small : i < 8)
      (found : [h,g,f,e,d,c,b,a][i]? = some b') {k : Nat → Trace}
      (rest : Link.Reaches domain (k b'.toNat) m exit) :
      Link.Reaches domain (.read 1 (rv.plus p i) k) m exit := by
    rw [offset i small]
    exact Link.Reaches.load (mapped i small) (value.bytes i b' found) rest
  cases order with
  | compact =>
    exact read 7 a (by decide) rfl <| read 6 b (by decide) rfl <|
      read 5 c (by decide) rfl <| read 4 d (by decide) rfl <|
      read 1 g (by decide) rfl <| read 2 f (by decide) rfl <|
      read 0 h (by decide) rfl <| read 3 e (by decide) rfl done
  | word =>
    exact read 4 d (by decide) rfl <| read 5 c (by decide) rfl <|
      read 6 b (by decide) rfl <| read 7 a (by decide) rfl <|
      read 0 h (by decide) rfl <| read 1 g (by decide) rfl <|
      read 2 f (by decide) rfl <| read 3 e (by decide) rfl done
  | number =>
    exact read 1 g (by decide) rfl <| read 2 f (by decide) rfl <|
      read 3 e (by decide) rfl <| read 0 h (by decide) rfl <|
      read 4 d (by decide) rfl <| read 5 c (by decide) rfl <|
      read 6 b (by decide) rfl <| read 7 a (by decide) rfl done

theorem octets.reaches {order : LoadOrder} {slot : Nat} {a b c d e f g h : UInt8} {exit : Link.Exit}
    {next : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Trace}
    (active : Frame domain v w pc m) (span : Pair.Span domain v m slot p [h,g,f,e,d,c,b,a])
    (inside : slot+8 ≤ 640)
    (done : Link.Reaches domain
      (next p a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat) m exit) :
    Link.Reaches domain (octets order rv (w 2) slot next) m exit := by
  have := active.stack.top
  have := active.stack.fits 2
  rw [active.sp]
  exact octets.load (by omega) (fun i lo hi => active.stack.mapped i (by omega) (by omega))
    span.pointer span.value done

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
