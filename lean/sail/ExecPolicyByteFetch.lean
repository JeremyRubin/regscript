import ExecPolicyByteFetchCode

/-! Carry the initialized empty descriptor across the first read.
  The selector count comes from the opcode, independently of the
  length of either value. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

open Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel i j : Nat} {xs ys : Bytes} {kind : Kind}
variable {source operand addr p len : Nat} {l r : UInt8} {bs : Bytes}
  {work : Work} {x y : Option Bytes}

def following (kind : Kind) (r : UInt8) (bs : Bytes) :=
  if kind.binary then r::bs else bs

def rightValue (kind : Kind) (y : Option Bytes) : Option Bytes :=
  if kind.binary then y else some []

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc policy p len : Nat) (m : RAM) (work : Work) (rest : Bytes) (x y : Option Bytes) :=
  ∃ a, Scratch v a m ∧
    match x, y with
    | some left, some right => ∃ fuel w i j,
        Active domain v w pc a ∧ VerifyMachine domain v a work ∧
        OperandReader (v 11) p len a rest ∧
        Span domain v a 560 i left ∧ Span domain v a 544 j right ∧
        Safe v i left ∧ Safe v j right ∧ w 10 = right.length ∧
        Link.AtPC text domain s fuel (policy+342) w a
    | _, _ => Answer text domain s v pc a false

def Resolve (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start offset source : Nat) (m : RAM) (sel : UInt8) (x : Option Bytes) :=
  ∀ {a t n}, Scratch v a m → Call domain v t pc start offset sel a →
    Link.AtPC text domain s n source t a → First text domain s v t (start+5) a x

theorem safeOfRetained (top : base v+624 = v 2) (keep : Retained v i xs) :
    Safe v i xs := by
  intro nonempty
  have := (keep nonempty).1
  omega

theorem FetchCode.start (code : FetchCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+87) w a)
    (active : Active domain v w pc a) :
    ∃ z, Active domain v w pc z ∧ Span domain v z 544 0 [] ∧
      (∀ k, k < base v+544 ∨ base v+544+16 ≤ k → z k = a k) ∧
      Link.AtPC text domain s (fuel+2) (policy+89) w z := by
  let u := put v 12 (base v+544)
  let z := SourceOp.output u 0 0 a
  have same (k : Nat) (away : k < base v+544 ∨ base v+544+16 ≤ k) : z k = a k :=
    SourceOp.output.keep (v := u) away
  have fields := SourceOp.output.fields (v := u) (m := a)
    (by decide : 0 < 2^64) (by decide : 0 < 2^64)
  have := active.stack.top
  have := active.stack.fits 2
  refine ⟨z, active.keep (.refl _) (fun k lo _ => same k (by omega)),
    ⟨fields.1, fields.2, ⟨by decide, ?_, ?_⟩, Or.inl rfl⟩, same, ?_⟩
  · exact fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)
  · simp
  apply hit.then_segment image (by decide)
  rw [code.zero, active.sp,
    show rv.plus (base v) 544 = base v+544 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 552 = base v+552 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store (by decide) (.store (by decide) (.tail _ _ _ _))

theorem FetchCode.selectKind (code : FetchCode (loadLinked text 0) policy operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+95) w m)
    (active : Active domain v w pc m) (op : v 12 = kind.code.toNat) :
    Link.AtPC text domain s (fuel+2) (if kind.binary then policy+97 else policy+341)
      (put w 10 39) m := by
  have route := code.select rv w
  dsimp only at route
  rw [active.kind, op, show put w 10 (rv.plus 0 39) 10 = 39 from rfl,
    show rv.plus 0 39 = 39 from rfl] at route
  have choose : 39 < kind.code.toNat ↔ kind.binary ≠ true := by cases kind <;> decide
  split <;> rename_i h
  · rw [if_neg (fun h' => choose.mp h' h)] at route
    exact hit.then_tail image (by decide) route
  rw [if_pos (choose.mpr h)] at route
  exact hit.then_tail image (by decide) route

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
