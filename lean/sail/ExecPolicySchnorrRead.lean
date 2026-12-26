import ExecPolicySchnorrReadCode

/-! Each source is resolved against the original bank and register
  state. A failed read exits immediately. Later reads must preserve
  both the earlier descriptors and the bytes to which they point. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

open Verifier Pair CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m a : RAM}
  {text bytes : List Nat} {pc policy operand source start offset p len fuel addr : Nat}
  {work : Work} {sel l r q : UInt8} {bs : Bytes} {x y z : Option Bytes}

def Resolve (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start source offset : Nat) (m : RAM) (sel : UInt8) (x : Option Bytes) :=
  ∀ {a t n}, Scratch v a m → Call domain v t pc start offset sel a →
    Link.AtPC text domain s n source t a → First text domain s v t (start+5) a x

private theorem readOne (site : Site (loadLinked text 0) policy operand start offset)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w a) (active : Active domain v w pc a)
    (inside : offset+16 ≤ 576) (room : v 10+352 ≤ 2^64)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len a (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) (writes : Scratch v a m)
    (resolve : Resolve text domain s v pc start source offset m sel x) :
    ∃ h, Scratch v h m ∧
      match x with
      | none => Answer text domain s v pc h false
      | some xs => ∃ n u i, Active domain v u pc h ∧ OperandReader (v 11) p len h bs ∧
        Span domain v h offset i xs ∧ Retained v i xs ∧
        (∀ k, (k < base v+offset ∨ base v+offset+16 ≤ k) →
          (k < v 11+16 ∨ v 11+24 ≤ k) → h k = a k) ∧
        Link.AtPC text domain s n (start+6) u h := by
  let b := OperandReader.advance (v 11) len (sel::bs) 1 a
  have cursor : OperandReader (v 11) p len b bs := input.skip (k := 1) (by simp)
  have read : Scratch v b m := writes.next
  obtain ⟨t, call, next⟩ := site.fetch reader image hit active inside room above header wire input
  have value := resolve read call next
  cases x with
  | none => exact ⟨b, read, site.failure layout image call value⟩
  | some xs =>
    obtain ⟨i, back, data, clear, kept⟩ := value
    obtain ⟨span, same, n, u, live, step⟩ := site.success image call inside back data clear
    have top := active.stack.top
    exact ⟨_, read.span top inside same, n, u, i, live,
      slotKeepsReader cursor top above apart inside same, span, kept,
      fun k away pos => (same k away).trans (store_outside _ _ _ _ _ pos), step⟩

theorem ReadCode.run (code : ReadCode text bytes addr policy operand)
    (reader : SourceOp.OperandCode (loadLinked text 0) operand source)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (kind : v 12 = 36) (data : VerifyMachine domain v m work)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (l::r::q::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (key : Resolve text domain s v pc (policy+436) source 16 m l x)
    (signature : Resolve text domain s v pc (policy+442) source 560 m r y)
    (message : Resolve text domain s v pc (policy+448) source 544 m q z) :
    ∃ h, Scratch v h m ∧
      match x, y, z with
      | some pk, some sig, some msg => ∃ n u i j d,
        Active domain v u pc h ∧ VerifyMachine domain v h work ∧
        OperandReader (v 11) p len h bs ∧
        Span domain v h 16 i pk ∧ Retained v i pk ∧
        Span domain v h 560 j sig ∧ Retained v j sig ∧
        Span domain v h 544 d msg ∧ Retained v d msg ∧
        Link.AtPC text domain s n (policy+454) u h
      | _, _, _ => Answer text domain s v pc h false := by
  have target := code.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun i hi => (saved.keep stack.room (by omega)).trans (rom.bytes i hi)⟩
  obtain ⟨_, live, first⟩ := entry.run image hit stack kind target
  obtain ⟨a, writes, step⟩ := readOne code.key reader entry.toLayout image first live
    (by decide) data.room header above wire (input.keep fun _ area => saved.keep stack.room (by omega))
    apart (fun _ area _ => saved.keep stack.room (by omega)) key
  cases x with
  | none => exact ⟨a, writes, step⟩
  | some pk =>
    obtain ⟨_, _, i, active, cursor, left, kp, _, second⟩ := step
    obtain ⟨b, stores, step⟩ := readOne code.signature reader entry.toLayout image second active
      (by decide) data.room header above wire cursor apart writes signature
    cases y with
    | none => exact ⟨b, stores, step⟩
    | some sig =>
      obtain ⟨_, _, j, frame, tail, mid, ks, same, third⟩ := step
      obtain ⟨h, changed, step⟩ := readOne code.message reader entry.toLayout image third frame
        (by decide) data.room header above wire tail apart stores message
      cases z with
      | none => exact ⟨h, changed, step⟩
      | some msg =>
        obtain ⟨n, u, d, final, rest, right, km, kept, next⟩ := step
        have top := stack.top
        have first := left.second (other := 560) kp (by decide) (by decide) (by decide) top above same
        exact ⟨h, changed, n, u, i, j, d, final, data.keep (fun k lo hi =>
          changed k (by omega) (by omega)), rest,
          first.second (other := 544) kp (by decide) (by decide) (by decide) top above kept, kp,
          mid.second (other := 544) ks (by decide) (by decide) (by decide) top above kept, ks,
          right, km, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
