import InputReserveReader

/-! Lift the common byte call including the EOF branch, and track the
  exact addresses modified by an operand read. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

theorem readAt.empty (args : readAt code pos off)
    (call : Replay.callTarget code (pos+2) = some (address 2234))
    (branch : testReader code (pos+4))
    (hit : Link.AtPC text domain s fuel pos w m)
    (access : Access domain f src len) (sp : w 2 = f)
    (data : OperandReader (f+24) src len m []) : Parsed domain s f w m none := by
  have first := args.launch call hit
  have addr : rv.plus (w 2) 24 = f+24 := by
    rw [sp]; have := access.room; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, same, zero, next⟩ := operand_eof byte_leaf first (pc := pos+4) rfl
    addr access.rd data
  have test := branch rv u
  rw [if_pos zero] at test
  exact Parsed.reject (next.then_tail verifier_image (by decide) test)
    (fun i h1 _ hq => readHeld same i h1 hq) Changes.refl

theorem readAt.byte (args : readAt code pos off)
    (call : Replay.callTarget code (pos+2) = some (address 2234))
    (branch : testReader code (pos+4))
    (hit : Link.AtPC text domain s fuel pos w m)
    (access : Access domain f src len) (sp : w 2 = f)
    (data : OperandReader (f+24) src len m (b::bs)) (slot : 54 ≤ off ∧ off ≤ 55) :
    ∃ t a, Link.AtPC text domain s (fuel+17) (pos+5) t a ∧ Held w t ∧ t 27 = w 27 ∧
      Changes f m a ∧ OperandReader (f+24) src len a bs ∧
      readLE a 1 (f+off) = b.toNat ∧ readLE a 4 (f+20) = readLE m 4 (f+20) := by
  have first := args.launch call hit
  have := access.room
  have := access.apart
  have addr (n : Nat) (small : n ≤ 55) : rv.plus (w 2) n = f+n := by
    rw [sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u, same, one, next, reader, byte⟩ := operand_byte byte_leaf first (pc := pos+4) rfl
    (addr 24 (by decide)) (addr off (by omega)) access.rd access.code data
    (by omega) (by omega) (by omega)
  have test := branch rv u
  rw [if_neg (by omega)] at test
  refine ⟨u, _, next.then_tail verifier_image (by decide) test,
    fun i h1 _ hq => readHeld same i h1 hq, readHeld same 27 (by decide) rfl, ?_, reader, byte, ?_⟩
  · intro i away
    unfold OperandReader.advance
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  unfold OperandReader.advance
  iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]

theorem readAt.word (args : readAt code (48+91) 20)
    (call : Replay.callTarget code (48+93) = some (address 2246))
    (hit : Link.AtPC text domain s fuel (48+91) w m)
    (access : Access domain f src len) (sp : w 2 = f)
    (data : OperandReader (f+24) src len m bs) :
    ∃ t a, Link.AtPC text domain s (fuel+58) (48+95) t a ∧ Held w t ∧ Changes f m a ∧
      readLE a 1 (f+55) = readLE m 1 (f+55) ∧
      t 10 = (if (OperandReader.word32 bs).isSome then 1 else 0) ∧
      ∀ x rest, OperandReader.word32 bs = some (x,rest) →
        OperandReader (f+24) src len a rest ∧ readLE a 4 (f+20) = x := by
  have first := args.launch call hit
  have := access.room
  have := access.apart
  have addr (n : Nat) (small : n ≤ 24) : rv.plus (w 2) n = f+n := by
    rw [sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t, a, same, bit, next, _, keep, valid⟩ := operand_word uleb_leaf first (pc := 48+95)
    rfl (addr 24 (by decide)) (addr 20 (by decide)) access.rd access.code data
    (by omega) (by omega) (by omega)
  exact ⟨t, a, next, fun i h1 _ hq => readHeld same i h1 hq,
    fun i away => keep i (by omega) (.inr (by omega)),
    read_same _ _ (fun i lo hi => keep i (by omega) (.inr (by omega))), bit, valid⟩

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
