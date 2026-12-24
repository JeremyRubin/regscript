import ExecPolicyPairMemory

/-! Return the failure flag immediately for either missing operand.
  A successful pair supplies the exact cursor, work fields and both
  live spans at the start of the opcode-specific fee calculation. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pair

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr start p q len : Nat}
  {l r : UInt8} {bs xs : Bytes} {work : Work} {x y : Option Bytes}

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start p len : Nat) (m : RAM) (work : Work) (rest : Bytes) (x y : Option Bytes) :=
  ∃ a, Scratch v a m ∧
    match x, y with
    | some left, some right => ∃ fuel w i j,
        Active domain v w pc a ∧ VerifyMachine domain v a work ∧
        OperandReader (v 11) p len a rest ∧
        Span domain v a 16 i left ∧ Span domain v a 560 j right ∧
        Link.AtPC text domain s fuel (start+12) w a
    | _, _ => Answer text domain s v pc a false

def Resolve (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start source : Nat) (m : RAM) (l r : UInt8) (x y : Option Bytes) :=
  (∀ {a t n}, Scratch v a m → Call domain v t pc start 16 l a →
    Link.AtPC text domain s n source t a → First text domain s v t (start+5) a x) ∧
  (∀ {a t n}, Scratch v a m → Call domain v t pc (start+6) 560 r a →
    Link.AtPC text domain s n source t a → SourceOp.Reads text domain s t (start+11) a y)

private theorem Code.secondRead (code : Code (loadLinked text 0) policy operand start)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (verify : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+6) w a) (active : Active domain v w pc a)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (writes : Scratch v a m) (left : Span domain v a 16 q xs) (keep : Retained v q xs)
    (resolve : ∀ {z t n}, Scratch v z m → Call domain v t pc (start+6) 560 r z →
      Link.AtPC text domain s n source t z → SourceOp.Reads text domain s t (start+11) z y) :
    Result text domain s v pc start p len m work bs (some xs) y := by
  let z := OperandReader.advance (v 11) len (r::bs) 1 a
  have cursor : OperandReader (v 11) p len z bs := input.skip (k := 1) (by simp)
  have read : Scratch v z m := writes.next
  obtain ⟨t, call, next⟩ := code.second.fetch reader image hit active (by decide) data.room
    above header wire input
  have right := resolve read call next
  cases y with
  | none => exact ⟨z, read, code.second.failure verify layout image call right⟩
  | some ys =>
    obtain ⟨j, back, bytes, clear⟩ := right
    obtain ⟨span, same, n, u, frame, endPC⟩ := code.second.success image call (by decide)
      back bytes clear
    have top := active.stack.top
    have changed := read.span top (by decide : 560+16 ≤ 576) same
    refine ⟨_, changed, n, u, q, j, frame, data.keep ?_,
      slotKeepsReader cursor top above apart (by decide : 560+16 ≤ 576) same,
      left.second keep top above ?_, span, endPC⟩
    · exact fun i lo hi => changed i (by omega) (by omega)
    exact fun i slot pos => (same i slot).trans (store_outside _ _ _ _ _ pos)

theorem Code.run (code : Code (loadLinked text 0) policy operand start)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (verify : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w a) (active : Active domain v w pc a)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (l::r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (writes : Scratch v a m)
    (resolve : Resolve text domain s v pc start source m l r x y) :
    Result text domain s v pc start p len m work bs x y := by
  let z := OperandReader.advance (v 11) len (l::r::bs) 1 a
  have cursor : OperandReader (v 11) p len z (r::bs) := input.skip (k := 1) (by simp)
  have read : Scratch v z m := writes.next
  obtain ⟨t, call, next⟩ := code.first.fetch reader image hit active (by decide) data.room
    above header wire input
  have left := resolve.1 read call next
  cases x with
  | none => exact ⟨z, read, code.first.failure verify layout image call left⟩
  | some xs =>
    obtain ⟨i, back, bytes, clear, keep⟩ := left
    obtain ⟨span, same, n, u, frame, step⟩ := code.first.success image call (by decide)
      back bytes clear
    have top := active.stack.top
    exact code.secondRead reader verify layout image step frame data header above below wire
      (slotKeepsReader cursor top above apart (by decide : 16+16 ≤ 576) same) apart
      (read.span top (by decide : 16+16 ≤ 576) same) span keep resolve.2

theorem Linked.run (linked : Linked text bytes addr policy operand source)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 2 ∨ v 12 = 8 ∨ v 12 = 9)
    (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (l::r::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : Resolve text domain s v pc (policy+block (v 12)) source m l r x y) :
    Result text domain s v pc (policy+block (v 12)) p len m work bs x y := by
  let index : Fin 47 := ⟨v 12, by omega⟩
  have table := linked.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩ index kind
  obtain ⟨_, active, enter⟩ := entry.run image hit stack rfl table
  have code : Code (loadLinked text 0) policy operand (policy+block (v 12)) := by
    unfold block
    split
    · exact linked.equal
    exact linked.bool
  exact code.run linked.reader linked.verify entry.toLayout image enter active data header above below
    wire (input.keep (fun i live => saved.keep stack.room (by omega))) apart
    (fun i area _ => saved.keep stack.room (by omega)) resolve

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pair
