import ExecPolicyCurveReadCode

/-! Both LOADCURVE formats consume a width byte. The descriptor
  borrow starts at its original position, including the width, even
  though the reader has already advanced to the fields. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 1024
set_option maxHeartbeats 250000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text bytes : List Nat} {pc policy byte p len fuel addr : Nat}
  {width : UInt8} {fields rest bs : Bytes}

def widthRAM (v : Registers) (m : RAM) (len : Nat) (width : UInt8) (bs : Bytes) :=
  storeLE (OperandReader.advance (v 11) len (width::bs) 1 (saved v m)) 1 (base v+560) width.toNat

theorem widthRAM.keep (stack : Stack domain v pc) :
    Pair.Scratch v (widthRAM v m len width bs) m := by
  intro i area pos
  have := stack.top
  unfold widthRAM OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ pos]
  exact saved.keep stack.room (by omega)

private theorem descriptor (stack : Stack domain v pc)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (width::(fields++rest)))
    (room : p+len < 2^64) (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    SourceOp.Borrow domain (widthRAM v m len width (fields++rest))
      (p+(len-(width::(fields++rest)).length)) (width::fields) := by
  have remaining := input.remaining
  have := input.separate
  have size : (width::fields).length ≤ (width::(fields++rest)).length := by simp
  refine SourceOp.Borrow.keep (m := m) ⟨by omega, fun i lo hi => wire i (by omega) (by omega), ?_⟩
    (fun i lo hi => widthRAM.keep stack i (by omega) (by omega))
  intro i b read
  apply input.bytes
  rw [← List.cons_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

private theorem ReadCode.fetch (code : ReadCode text bytes addr policy byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (policy+416) w (saved v m))
    (active : Active domain v w pc (saved v m))
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (width::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p) :
    let a := widthRAM v m len width bs
    ∃ n u, Live domain v u pc a ∧ u 9 = len-(width::bs).length ∧
      OperandReader (v 11) p len a bs ∧ readLE a 1 (base v+560) = width.toNat ∧
      Link.AtPC text domain s n (policy+422) u a := by
  have := active.stack.top
  have := active.stack.fits 2
  have := input.room
  have current : OperandReader (v 11) p len (saved v m) (width::bs) :=
    input.keep (fun _ area => saved.keep active.stack.room (by omega))
  let r := put (args rv w (len-(width::bs).length)) 1 (address (policy+421))
  have enter : Link.AtPC text domain s (fuel+5) byte r (saved v m) := by
    apply hit.then_segment leaf.toImage (by decide)
    rw [code.setup, active.reader, show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => header i (by omega) (by omega)) current.pos ?_
    rw [Replay.direct_call code.call]
    exact Link.Reaches.tail _ _ _ _
  have rd : r 10 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have dst : r 11 = base v+560 := by
    change rv.plus (w 2) 560 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, keep, ok, done, tail, stored⟩ := operand_byte leaf enter (pc := policy+421)
    rfl rd dst header wire current (by omega) (by omega) (by omega)
  have live : Live domain v r pc (saved v m) := by
    refine ⟨?_, active.machine, active.reader⟩
    unfold r args
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have status := code.status u
  rw [if_neg (by omega)] at status
  refine ⟨_, u, live.keep keep ?_, keep 9 rfl, tail, stored,
    done.then_tail leaf.toImage (by decide) status⟩
  intro i lo hi
  unfold widthRAM OperandReader.advance
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem ReadCode.run (code : ReadCode text bytes addr policy byte)
    (entry : Entry (loadLinked text 0) policy) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel policy v m) (stack : Stack domain v pc)
    (kind : v 12 = 35) (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (width::(fields++rest)))
    (room : p+len < 2^64) (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr) :
    let a := widthRAM v m len width (fields++rest)
    if 66 < width.toNat then Answer text domain s v pc a false
    else ∃ n u, Live domain v u pc a ∧ u 9 = len-(width::(fields++rest)).length ∧
      u 10 = width.toNat ∧ readLE a 1 (base v+560) = width.toNat ∧
      OperandReader (v 11) p len a (fields++rest) ∧
      SourceOp.Borrow domain a (p+(len-(width::(fields++rest)).length)) (width::fields) ∧
      Link.AtPC text domain s n (if width = 0 then policy+844 else policy+426) u a := by
  intro a
  have image := leaf.toImage
  have target := code.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun i hi => (saved.keep stack.room (by omega)).trans (rom.bytes i hi)⟩
  obtain ⟨_, active, first⟩ := entry.run image hit stack kind target
  obtain ⟨n, u, live, pos, tail, stored, next⟩ := code.fetch leaf first active header above wire input apart
  have := stack.top
  have := stack.fits 2
  let t := put u 10 width.toNat
  have check : Link.AtPC text domain s (n+2)
      (if width.toNat = 0 then policy+844 else policy+424) t a := by
    apply next.then_segment image (by decide)
    rw [code.width, live.sp, show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) stored ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  have keep : Live domain v t pc a := live.keep (.put_reg _ _ _ rfl) (fun _ _ _ => rfl)
  have span := descriptor stack wire input room apart
  by_cases named : width = 0
  · subst width
    rw [if_neg (by decide), if_pos rfl]
    rw [if_pos (show (0 : UInt8).toNat = 0 from rfl)] at check
    exact ⟨_, t, keep, pos, rfl, stored, tail, span, check⟩
  rw [if_neg (show width.toNat ≠ 0 from fun eq => named (UInt8.toNat_inj.mp eq))] at check
  have bound := code.bound t
  rw [show t 10 = width.toNat from rfl] at bound
  have done := keep.keep (.put_reg _ 11 66 rfl) (a := a) (fun _ _ _ => rfl)
  split
  · rw [if_pos (by assumption)] at bound
    exact done.toFrame.abort entry.toLayout image (check.then_tail image (by decide) bound)
  rw [if_neg (by assumption)] at bound
  exact ⟨_, _, done, pos, rfl, stored, tail, span, check.then_tail image (by decide) bound⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
