import WalkReadTag

/-! DIGITS omits the zero offset exactly for tags in [0x62, 0x80).
The linked scanner uses a signed comparison for both bounds. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def digitsArgs (op : Alu) (w : Registers) (n : Nat) :=
  let tag := op.signed 8 n
  let wide := op.ltU (op.signedKey tag) (op.signedKey 98)
  let t := put (put w 10 tag) 11 wide
  put (put t 11 (op.plus wide 1)) 10 (op.plus (w 8) 0)

structure Digits (text : List Nat) (start byte take : Nat) : Prop where
  tag : ReadTag text start (start+546) byte
  tail : TailTake text start take
  size : ∀ op w, runSegment (loadLinked text 0) op 5 (start+552) w =
    .read 1 (op.plus (w 2) 24) fun n => .tail (address (start+542)) (digitsArgs op w n)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}

def digitsRest (x : UInt8) := if 98 ≤ x ∧ x < 128 then 1 else 2

theorem digitsSize (x : UInt8) : digitsArgs rv w x.toNat 11 = digitsRest x := by
  exact (show ∀ i : Fin 256, rv.plus
    (rv.ltU (rv.signedKey (rv.signed 8 i.val)) (rv.signedKey 98)) 1 =
    digitsRest (UInt8.ofFin i) by decide +kernel) x.toFin

theorem Digits.run (code : Digits text start byte take) :
    Parses text (start+546) bs (Wire.fixed (digitsRest (bs.headD 0)+1) bs) := by
  intro domain s fuel pc p len v w a m hit frame h input same rd
  have first := code.tag.run hit frame h input same rd
  cases bs with
  | nil => exact first
  | cons x xs =>
    obtain ⟨n,t,z,next,live,saved,tag,rest,away⟩ := first
    have := h.top
    have := h.room
    have := h.fits 2
    have move : Link.AtPC text domain s (n+5) (start+542) (digitsArgs rv t x.toNat) z := by
      apply next.then_segment code.tag.leaf.toImage (by decide)
      rw [code.size, live.sp, show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) tag
        (Link.Reaches.tail _ _ _ _)
    have args : Frame domain v pc (digitsArgs rv t x.toNat) z := by
      unfold digitsArgs
      iterate 4 refine Frame.write ?_ _ _ (by decide)
      exact live
    have reader : rv.plus (t 8) 0 = v 12 := by rw [saved]; exact Nat.mod_eq_of_lt (h.fits 12)
    have out := code.tail.run move args h rest away reader (digitsSize x)
    rw [fixed_span] at out ⊢
    rw [List.headD_cons, List.length_cons, List.drop_succ_cons]
    split at out
    · rw [if_pos (by omega)]
      obtain ⟨u, same', result⟩ := out
      exact ⟨u, same', result⟩
    rw [if_neg (by omega)]
    exact out

theorem Digits.rule (code : Digits text start byte take)
    (family : b.toNat / 16 = 9) : Special text start b bs := by
  obtain ⟨loop, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  constructor
  · rw [handler, if_neg loop, if_neg (no_extended (by rw [family]; decide) ff), family]; rfl
  intro dir current depth
  have eq : ReleaseRange.physical Extensions.reader dir current depth b bs =
      Wire.fixed (digitsRest (bs.headD 0)+1) bs := by
    have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [family]; decide
    rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem ff]
    simp only [Extensions.Packing.scan_ordinary mem, family, digitsRest]
    by_cases small : 98 ≤ bs.headD 0 ∧ bs.headD 0 < 128
    · simp only [small, and_true, ↓reduceIte]
      cases Wire.fixed 2 bs <;> rfl
    simp only [small, and_false, ↓reduceIte]
    cases ok : Wire.fixed 3 bs <;>
      simp [ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [eq, family]
  exact code.run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
