import ExecPolicySizeOperand
import ExecPolicySizePeek

/-! Complete the linked SIZE dispatch. Both branches consume one
  selector, and neither charges the length of the value. -/
namespace RegScript.RV64.SailProof.PolicyOp.Size

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {pc policy fuel operand source word addr p len n : Nat}
  {work : Work} {sel : UInt8} {bs : List UInt8} {value : Option (List UInt8)}

theorem Linked.ordinary (linked : Linked text bytes addr policy operand source word)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy+587) w m)
    (active : Active domain v w pc m) (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs))
    (resolve : ∀ {t k}, t 10 = v 10 → t 12 = base v+16 → SourceOp.Args t (policy+592) sel →
      Link.AtPC text domain s k source t (OperandReader.advance (v 11) len (sel::bs) 1 m) →
      SourceOp.Reads text domain s t (policy+592) (OperandReader.advance (v 11) len (sel::bs) 1 m)
        value) :
    Result text domain s v pc word (OperandReader.advance (v 11) len (sel::bs) 1 m)
      (value.map List.length) := by
  have setup := linked.code.setup rv w
  rw [Replay.direct_call linked.code.call] at setup
  let args := put (verifyArgs rv w) 1 (address (policy+592))
  have start : Link.AtPC text domain s (fuel+5) operand args m :=
    hit.then_tail image (by decide) setup
  have := active.stack.top
  have := active.stack.fits 2
  have out : args 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have machine : args 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits 10)
  have rd : args 11 = v 11 := by
    change rv.plus (w 19) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have frame : Active domain v args pc m := by
    refine ⟨?_, active.machine, active.dest, active.kind, active.reader⟩
    unfold args verifyArgs
    iterate 4 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  obtain ⟨t, kept, current, selector, dest, next⟩ := linked.reader.enter image start
    (by rw [rd]; exact header) wire (sel := sel) (bs := bs) (by rw [rd]; exact input)
  rw [rd] at next
  have ptr := current.trans machine
  have span := dest.trans out
  exact linked.code.resolved layout image
    (frame.keep kept (fun i lo hi => store_outside _ _ _ _ _ (by omega))) span
    (resolve ptr span ⟨kept 1 rfl, linked.code.room, selector,
      by rw [ptr]; exact room, by omega⟩ next)

theorem Linked.run (linked : Linked text bytes addr policy operand source word)
    (entry : Entry (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel policy v m)
    (stack : Stack domain v pc) (kind : v 12 = 11)
    (data : VerifyMachine domain v m work) (size : readLE m 8 (v 10+88) = n)
    (header : Mapped domain 24 (v 11)) (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (wire : Mapped domain len p) (input : OperandReader (v 11) p len m (sel::bs))
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (rom : Link.Rodata domain addr bytes m) (safe : addr+bytes.length ≤ base v ∨ v 2 ≤ addr)
    (resolve : ∀ {t k}, t 10 = v 10 → t 12 = base v+16 → SourceOp.Args t (policy+592) sel →
      Link.AtPC text domain s k source t (verifyRAM v len (sel::bs) m) →
      SourceOp.Reads text domain s t (policy+592) (verifyRAM v len (sel::bs) m) value) :
    Result text domain s v pc word (verifyRAM v len (sel::bs) m)
      (if sel = 15 then some n else value.map List.length) := by
  have table := linked.target (m := saved v m) (domain := domain)
    ⟨rom.mapped, fun j hj => (saved.keep stack.room (by omega)).trans (rom.bytes j hj)⟩
  obtain ⟨_, active, first⟩ := entry.run image hit stack kind table
  have held : OperandReader (v 11) p len (saved v m) (sel::bs) :=
    input.keep (fun i h => saved.keep stack.room (by omega))
  have machine : VerifyMachine domain v (saved v m) work :=
    data.keep (fun i lo hi => saved.keep stack.room (by omega))
  obtain ⟨w, frame, pos, next⟩ := linked.code.read image first active machine header wire held
  split
  · next program =>
      rw [if_pos program] at next
      have length : readLE (saved v m) 8 (v 10+88) = n :=
        (read_same _ _ (fun i lo hi => saved.keep stack.room (by omega))).trans size
      exact ⟨_, fun _ _ => rfl, linked.code.programSize image next frame machine
        above below held pos length⟩
  next source =>
    rw [if_neg source] at next
    exact linked.ordinary entry.toLayout image next frame data.room above header wire held resolve

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Size
