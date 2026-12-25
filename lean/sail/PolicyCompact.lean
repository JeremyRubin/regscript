import PolicySkip
import VerifierCompact

/-! The two policy CompactSize calls share an eight-byte output slot.
  The reader in s0 and both saved registers must survive either call. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure ReadCompact (text : List Nat) (start compact off : Nat) : Prop where
  leaf : Link.Leaf text compact rsCompactBytes
  call : Replay.callTarget (loadLinked text 0) (start+off) = some (address compact)
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (start+off+2) w =
    if w 10 = 0 then .tail (address (start+61)) w else .tail (address (start+off+3)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {off compact s0 : Nat}

theorem saveReader (h : Active v m w a s0) (r : Resources domain v p len pc)
    (arg : w 10 = v 10) : Active v m (put w 8 (rv.plus (w 10) 0)) a := by
  refine ⟨⟨h.sp, ?_, ?_⟩, h.kept, h.intact⟩
  · change rv.plus (w 10) 0 = v 10
    rw [arg]; exact Nat.mod_eq_of_lt (r.fits 10)
  intro i q sp free
  rw [put, if_neg (by simp [slots] at free; omega)]
  exact h.quiet i q sp free

theorem localSlot (h : Active v m w a s0) (r : Resources domain v p len pc) :
    rv.plus (w 2) 8 = base v+8 := by
  rw [h.sp]
  exact Nat.mod_eq_of_lt (by have := r.top; have := r.fits 2; omega)

theorem ReadCompact.run (code : ReadCompact text start compact off)
    (exit_ : Exit text start) (hit : Link.AtPC text domain s fuel compact w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs)
    (link : w 1 = address (start+off+2)) (rd : w 10 = v 10) (out : w 11 = base v+8) :
    match VM.readCompact bs with
    | none => Done text domain s v pc p len m none
    | some (k, rest) => ∃ t z, Active v m t z ∧ OperandReader (v 10) p len z rest ∧
        readLE z 8 (base v+8) = k ∧
        Link.AtPC text domain s (fuel+81) (start+off+3) t z := by
  have := r.top
  have := r.fits 2
  have := r.reader
  have := r.bytes
  obtain ⟨t, abi, status, back, result⟩ := operand_compact code.leaf hit link rd out
    r.header r.program input (by omega) (by omega) (by omega)
  have live : Active v m t (Verifier.Compact.after (v 10) (base v+8) p len bs a) := by
    refine ⟨(h.resume abi).toLive, fun i away cursor => ?_, fun i lo hi => ?_⟩
    · exact (Verifier.Compact.outside i cursor (by omega)).trans (h.kept i away cursor)
    exact (Verifier.Compact.outside i (by omega) (by omega)).trans (h.intact i lo hi)
  have test := code.test t
  cases read : VM.readCompact bs with
  | none =>
    rw [read] at status
    have zero : t 10 = 0 := status
    rw [if_pos zero] at test
    exact exit_.reject (back.then_tail code.leaf.toImage (by decide) test) live r
  | some pair =>
    obtain ⟨k, rest⟩ := pair
    rw [read] at status
    have one : t 10 = 1 := status
    rw [if_neg (by omega)] at test
    obtain ⟨next, value⟩ := result _ _ read
    exact ⟨t, _, live, next, value, back.then_tail code.leaf.toImage (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
