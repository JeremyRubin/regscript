import ExecPolicyArithRead

/-! Join the selector read, source resolution and status branch.
  The reader advances once, even if the chosen source is absent. -/
namespace RegScript.RV64.SailProof.PolicyOp.Arith

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel site byte source addr p len : Nat}
  {sel kind l r : UInt8} {bs : Bytes} {work : Work} {x y : Option Bytes}

def Loaded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v w : Registers)
    (pc site p len : Nat) (m : RAM) (bs : Bytes) (sel : UInt8) (x : Option Bytes) :=
  ∃ a, Scratch v a m ∧
    match x with
    | none => Answer text domain s v pc a false
    | some xs => ∃ n u i,
      Active domain v u pc a ∧ u 20 = w 20 ∧ OperandReader (v 11) p len a bs ∧
      readLE a 1 (base v+560) = sel.toNat ∧ Span domain v a 16 i xs ∧
      Link.AtPC text domain s n (site+11) u a

theorem ReadCode.fetch (code : ReadCode (loadLinked text 0) policy site byte source)
    (layout : Layout (loadLinked text 0) policy) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel site w a) (active : Active domain v w pc a)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (input : OperandReader (v 11) p len a (sel::bs))
    (writes : Scratch v a m) (resolve : ByteOp.Resolve text domain s v pc (site+5) 16 source m sel x) :
    Loaded text domain s v w pc site p len m bs sel x := by
  let z := taggedRAM v len sel bs a
  have top := active.stack.top
  have read : Scratch v z m := by
    intro k area cursor
    unfold z taggedRAM OperandReader.advance
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
    exact writes k area cursor
  obtain ⟨u, held, saved, tail, tag, next⟩ := code.tag leaf hit active above header wire apart input
  obtain ⟨t, call, fixed, start⟩ := code.invoke leaf.toImage next held room tag
  have value := resolve read call start
  cases x with
  | none =>
    obtain ⟨_, r, keep, zero, back⟩ := value
    have test := code.status r
    rw [if_pos zero] at test
    exact ⟨z, read, (call.active.toFrame.keep keep (fun _ _ _ => rfl)).abort layout leaf.toImage
      (back.then_tail leaf.toImage (by decide) test)⟩
  | some xs =>
    obtain ⟨i, ⟨n, r, keep, one, back⟩, bytes, clear, _⟩ := value
    have test := code.status r
    rw [one, if_neg (by decide)] at test
    have same (k : Nat) (away : k < base v+16 ∨ base v+16+16 ≤ k) :
        SourceOp.output t i xs.length z k = z k :=
      SourceOp.output.keep (by rw [call.out]; exact away)
    have := bytes.room
    have fields := SourceOp.output.fields (v := t) (m := z)
      (show i < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [call.out] at fields
    rw [call.machine] at clear
    exact ⟨_, read.span top (by decide : 16+16 ≤ 576) same, n+1, r, i,
      call.active.keep keep (fun k lo _ => same k (by omega)),
      (keep 20 rfl).trans (fixed.trans saved),
      slotKeepsReader tail top above apart (by decide : 16+16 ≤ 576) same,
      (read_same _ _ (fun k lo hi => same k (by omega))).trans tag,
      ⟨fields.1, fields.2, bytes, clear⟩, back.then_tail leaf.toImage (by decide) test⟩

theorem InputCode.enter (code : InputCode text bytes addr policy byte source)
    (entry : Entry (loadLinked text 0) policy)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (lo : 4 ≤ v 12) (hi : v 12 ≤ 7)
    (above : v 2 ≤ v 11) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m bs)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr) :
    ∃ w a, Active domain v w pc a ∧ Scratch v a m ∧ OperandReader (v 11) p len a bs ∧
      Link.AtPC text domain s (fuel+20+3) (policy+40) w a := by
  have table := code.table (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
    ⟨v 12, by omega⟩ lo hi
  obtain ⟨u, frame, initial⟩ := entry.run code.leaf.toImage hit stack rfl table
  let a := storeLE (saved v m) 1 (base v+544) 0
  have := stack.top
  have := stack.fits 2
  have same (k : Nat) (slot : k < base v+544 ∨ base v+545 ≤ k)
      (outside : k < base v+576 ∨ v 2 ≤ k) : a k = m k :=
    (store_outside _ _ _ _ _ slot).trans (saved.keep stack.room outside)
  refine ⟨put u 10 32, a, frame.keep (.put_reg _ _ _ rfl)
    (fun _ lo _ => store_outside _ _ _ _ _ (by omega)),
    fun k area _ => same k (by omega) (by omega),
    input.keep (fun k live => same k (by omega) (by omega)), ?_⟩
  apply initial.then_segment code.leaf.toImage (by decide)
  rw [code.start, frame.sp, show rv.plus (base v) 544 = base v+544 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  dsimp only
  rw [frame.kind, show put u 10 (rv.plus 0 32) 10 = 32 from rfl, if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Arith
