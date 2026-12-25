import ExecSliceDecodeCode
import ExecSliceFrame

/-! The two scalar forms infer the same default width. An empty bit
  slice rounds up to one byte, while an empty byte slice stays empty. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch ReleaseSliceFields

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {slice pc fuel ptr : Nat} {a b c d : UInt8} {f : Fields} {indexed : Bool}

variable {count : Nat} {tail : Bytes} {short : Bool}

structure ScalarFields (w : Registers) (short : Bool) (ptr : Nat) (a b c : UInt8) : Prop where
  inferred : w 10 = Slice.usual a c
  flags : w 13 = rv.signed 8 a.toNat
  data : w 14 = ptr
  length : w 18 = c.toNat
  start : w 21 = b.toNat
  selector : w 11 = (a &&& (if short then 15 else 63)).toNat
  bytes : w 22 = (decide (a ≥ 128)).toNat
  indexed : w 12%2 = (a &&& 64 != 0).toNat

private theorem flagBits (a : UInt8) :
    let flags := rv.signed 8 a.toNat
    rv.mask flags 15 = (a &&& 15).toNat ∧ rv.mask flags 63 = (a &&& 63).toNat ∧
    rv.right flags 63 = (decide (a ≥ 128)).toNat ∧
    rv.right (rv.left flags 56) 62 % 2 = (a &&& 64 != 0).toNat :=
  (show ∀ i : Fin 256, let x := UInt8.ofFin i
    let flags := rv.signed 8 x.toNat
    rv.mask flags 15 = (x &&& 15).toNat ∧ rv.mask flags 63 = (x &&& 63).toNat ∧
    rv.right flags 63 = (decide (x ≥ 128)).toNat ∧
    rv.right (rv.left flags 56) 62 % 2 = (x &&& 64 != 0).toNat by decide +kernel) a.toFin

private theorem DecodeCode.inferWidth (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+56) w m)
    (active : Active domain v w pc m) (status : w 10 = 1)
    (raw : Borrowed domain (base v) ptr count m (a::b::c::tail)) (room : 3 ≤ count) :
    ∃ n t, Active domain v t pc m ∧ t 19 = w 19 ∧ t 10 = Slice.usual a c ∧
      t 13 = rv.signed 8 a.toNat ∧ t 18 = c.toNat ∧ t 14 = ptr ∧
      (Link.AtPC text domain s n (slice+65) t m ∨ Link.AtPC text domain s n (slice+70) t m) := by
  have check := code.present w
  rw [status, if_neg (by decide)] at check
  let t := shortArgs rv w ptr a.toNat c.toNat
  have held : Active domain v t pc m := by
    unfold t shortArgs
    iterate 4 refine Active.put ?_ _ _ (by decide)
    exact active
  have test : Link.AtPC text domain s (fuel+1+5)
      (if 128 ≤ a.toNat then slice+65 else slice+62) t m := by
    have := active.stack.top
    have := active.stack.fits 2
    have := raw.fits
    apply (hit.then_tail image (by decide) check).then_segment image (by decide)
    rw [code.flags, active.sp, show rv.plus (base v) 0 = base v from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load raw.slot raw.pointer ?_
    rw [show rv.plus ptr 0 = ptr+0 from Nat.mod_eq_of_lt (by omega),
      show rv.plus ptr 2 = ptr+2 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 0 (by omega) a rfl) ?_
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 2 (by omega) c rfl) ?_
    have sign : rv.signedKey (t 13) < rv.signedKey 0 ↔ 128 ≤ a.toNat := (Slice.tag_bits a).2
    dsimp only
    by_cases bytes : 128 ≤ a.toNat
    · rw [if_pos (sign.mpr bytes), if_pos bytes]; exact Link.Reaches.tail _ _ _ _
    rw [if_neg (mt sign.mp bytes), if_neg bytes]; exact Link.Reaches.tail _ _ _ _
  by_cases bytes : 128 ≤ a.toNat
  · rw [if_pos bytes] at test
    exact ⟨_, _, held, rfl, Slice.byte_width a c bytes, rfl, rfl, rfl, .inl test⟩
  rw [if_neg bytes] at test
  have empty := code.empty t
  rw [show t 18 = c.toNat from rfl] at empty
  by_cases zero : c.toNat = 0
  · rw [if_pos zero] at empty
    have run := (test.then_tail image (by decide) empty).then_tail image (by decide) (code.unit rv t)
    have one : rv.plus 0 1 = Slice.usual a c := by
      rw [Slice.usual, inferred, if_neg bytes, zero]
      rfl
    exact ⟨_, _, held.put 10 _ (by decide), rfl, one, rfl, rfl, rfl, .inr run⟩
  rw [if_neg zero] at empty
  have run := (test.then_tail image (by decide) empty).then_tail image (by decide) (code.roundUp rv t)
  exact ⟨_, _, (held.put 10 _ (by decide)).put 10 _ (by decide), rfl,
    Slice.bit_width a c bytes zero, rfl, rfl, rfl, .inl run⟩

theorem DecodeCode.readFlags (code : DecodeCode (loadLinked text 0) slice)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (slice+56) w m)
    (active : Active domain v w pc m) (status : w 10 = 1)
    (kind : w 19 = if short then 48 else 0)
    (raw : Borrowed domain (base v) ptr count m (a::b::c::tail)) (room : 3 ≤ count) :
    ∃ n t, Active domain v t pc m ∧ ScalarFields t short ptr a b c ∧
      Link.AtPC text domain s n (if short then slice+79 else slice+95) t m := by
  obtain ⟨n, r, held, mode, width, flags, size, data, test⟩ :=
    code.inferWidth image hit active status raw room
  let t := put r 15 (rv.plus 0 48)
  have branch : Link.AtPC text domain s (n+2) (if short then slice+72 else slice+67) t m := by
    have op : t 19 = if short then 48 else 0 := mode.trans kind
    have mask : t 15 = 48 := rfl
    unfold t at op mask
    rcases test with hit | hit
    · have go := code.mode rv r
      dsimp only at go
      rw [op, mask] at go
      cases short <;> exact hit.then_tail image (by decide) go
    have go := code.unitMode rv r
    dsimp only at go
    rw [op, mask] at go
    cases short <;> exact hit.then_tail image (by decide) go
  let u := put t 11 (if short then rv.plus 0 15 else rv.plus 0 63)
  have setup : ∃ f, Link.AtPC text domain s f (slice+73) u m := by
    cases short
    · exact ⟨_, branch.then_tail image (by decide) (code.longMask rv t)⟩
    exact ⟨_, branch.then_tail image (by decide) (code.shortMask rv t)⟩
  obtain ⟨cost, beginFlags⟩ := setup
  have out : Link.AtPC text domain s (cost+6) (if short then slice+79 else slice+95)
      (prefixFields rv u b.toNat) m := by
    have := raw.fits
    apply beginFlags.then_segment image (by decide)
    rw [code.fields, show u 14 = ptr from data,
      show rv.plus ptr 1 = ptr+1 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => raw.mapped i (by omega) (by omega))
      (raw.bytes 1 (by omega) b rfl) ?_
    dsimp only
    rw [show prefixFields rv u b.toNat 19 = if short then 48 else 0 from mode.trans kind,
      show prefixFields rv u b.toNat 15 = 48 from rfl]
    cases short <;> exact Link.Reaches.tail _ _ _ _
  have live : Active domain v (prefixFields rv u b.toNat) pc m := by
    unfold prefixFields u t
    iterate 7 refine Active.put ?_ _ _ (by decide)
    exact held
  obtain ⟨lo, hi, bytes, index⟩ := flagBits a
  refine ⟨_, _, live, ⟨width, flags, data, size, rfl, ?_, ?_, ?_⟩, out⟩
  · change rv.mask (r 13) (if short then rv.plus 0 15 else rv.plus 0 63) = _
    rw [flags]
    cases short
    · exact hi
    exact lo
  · change rv.right (r 13) 63 = _
    rw [flags]
    exact bytes
  change rv.right (rv.left (r 13) 56) 62 % 2 = _
  rw [flags]
  exact index

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
