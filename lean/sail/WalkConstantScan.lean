import WalkConstantLiteral
import WalkConstantID
import WalkSpecial

/-! Connect both packed constant encodings to one preflight step. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}
variable {reader d addr pos : Nat} {bytes : List Nat} {wire : List UInt8}

private theorem opcode (family : b.toNat / 16 = 2) :
    Extensions.opcode b bs =
      match bs with
      | tag :: id :: _ => if tag = 255 ∧ 16 ≤ id ∧ id ≤ 22 then some .initial else none
      | _ => none := by
  have empty : Extensions.opcode b [] = none :=
    (show ∀ j : Fin 256, let h := UInt8.ofFin j
      h.toNat / 16 = 2 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  unfold Extensions.opcode at empty ⊢
  split
  · rename_i op eq
    rw [eq] at empty
    contradiction
  simp [family]
  match bs with
  | [] | [_] | _::_::_ => rfl

private theorem escapedFrame (tail : List UInt8) :
    activeFrame (255::tail) =
      match tail with
      | id :: rest => if 16 ≤ id ∧ id ≤ 22 then some (.op [255,id] rest)
          else ReleaseConstantFields.frame (255::tail)
      | [] => none := by
  cases tail with
  | nil => rfl
  | cons id rest =>
    by_cases selected : 16 ≤ id ∧ id ≤ 22
    · have small : id < 253 := show id.toNat < 253 from Nat.lt_of_le_of_lt
        (show id.toNat ≤ 22 from selected.2) (by decide)
      have bounds : 16 ≤ id.toNat ∧ id.toNat ≤ 22 := ⟨selected.1, selected.2⟩
      simp [activeFrame, VM.readCompact, small, idFrame, selected, bounds.1, bounds.2]
    simp only [activeFrame, selected, ↓reduceIte, ReleaseConstantFields.frame]
    cases read : VM.readCompact (id::rest) with
    | none => rfl
    | some pair =>
      obtain ⟨k, suffix⟩ := pair
      have other : ¬(16 ≤ k ∧ k ≤ 22) := by
        intro hyp
        have eq := (List.cons.inj (Wire.smallCompact _ _ _ (by omega) read)).1
        have eq' : id.toNat = k := by rw [eq]; simp; omega
        exact selected ⟨show 16 ≤ id.toNat by omega, show id.toNat ≤ 22 by omega⟩
      simp only [Option.map_some, idFrame, other, ↓reduceIte, Option.bind, bind,
        ReleaseConstantFields.lastID, pure, Pure.pure]
      split <;> rfl

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 2) :
    ReleaseRange.physical Extensions.reader dir current depth b bs = activeFrame bs := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have fallback (tail : List UInt8) :
      ReleaseRange.physical ReleaseControl.frame dir current depth b tail =
        ReleaseConstantFields.frame tail := by
    cases ok : ReleaseConstantFields.frame tail <;>
      simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl
  rw [ReleaseRange.physical, Extensions.reader, opcode family]
  simp only [Extensions.Alu.scan_other (h := b) (by omega)]
  match bs with
  | [] => exact fallback []
  | [tag] =>
    by_cases escape : tag = 255
    · subst tag; exact fallback _
    rw [show activeFrame [tag] = ReleaseConstantFields.frame [tag] from by simp [activeFrame, escape]]
    exact fallback _
  | tag :: id :: rest =>
    by_cases escape : tag = 255
    · subst tag
      rw [escapedFrame]
      by_cases selected : 16 ≤ id ∧ id ≤ 22
      · simp [selected, Extensions.Opcode.frame, fixed_span]
        rfl
      simp only [selected, true_and, ↓reduceIte]
      exact fallback _
    simp only [escape, false_and, ↓reduceIte]
    rw [show activeFrame (tag::id::rest) = ReleaseConstantFields.frame (tag::id::rest)
      from by simp [activeFrame, escape]]
    exact fallback _

private theorem Reader.peek (r : Reader text start compact take)
    (loop : LoopEntry text start reader) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (start+87) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a bs) (ptr : w 5 = p)
    (next : w 6 = len-bs.length) (mode : w 8 = v 11) (scan : v 11 ≠ 0)
    (rd : w 12 = v 12) (pos : w 16+1 = len-bs.length) (last : w 17 = len) :
    OperandStep text domain s v pc p len m (activeFrame bs) := by
  have test := r.code.empty w
  rw [next, last] at test
  cases bs with
  | nil =>
    rw [if_neg (by simp)] at test
    have empty := hit.then_tail r.leaf.toImage (by decide) test
    have last := empty.then_tail r.leaf.toImage (by decide) (r.code.truncated rv w)
    obtain ⟨u, abi, value, back⟩ := (frame.write 10 _ (by decide)).finish loop.pop
      r.leaf.toImage last (Restores.refl _) (fun _ _ _ => rfl)
    exact ⟨_, same, _, u, abi, value, back⟩
  | cons tag bs =>
    have := input.range
    have := input.remaining
    have active : len-(tag::bs).length < len := by simp only [List.length_cons] at *; omega
    rw [if_pos (by omega)] at test
    have first := hit.then_tail r.leaf.toImage (by decide) test
    have step : Link.AtPC text domain s (fuel+1+4)
        (if tag = 255 then start+348 else start+282) (Constant.peek rv w tag.toNat) a := by
      apply first.then_segment r.leaf.toImage (by decide)
      rw [r.code.peek, ptr, next,
        show rv.plus p (len-(tag::bs).length) = p+(len-(tag::bs).length)
          from Nat.mod_eq_of_lt (by omega),
        show rv.plus (p+(len-(tag::bs).length)) 0 = p+(len-(tag::bs).length)
          from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => h.program i (by omega) (by omega)) input.head ?_
      dsimp only
      have iff : tag.toNat = rv.plus 0 255 ↔ tag = 255 := by
        change tag.toNat = (255 : UInt8).toNat ↔ _
        exact UInt8.toNat_inj
      by_cases eq : tag = 255
      · rw [if_pos (iff.mpr eq), if_pos eq]; exact Link.Reaches.tail _ _ _ _
      rw [if_neg (mt iff.mp eq), if_neg eq]; exact Link.Reaches.tail _ _ _ _
    have live (op : Alu) : Frame domain v pc (Constant.peek op w tag.toNat) a := by
      unfold Constant.peek
      iterate 3 refine Frame.write ?_ _ _ (by decide)
      exact frame
    by_cases escape : tag = 255
    · subst tag
      rw [if_pos rfl] at step
      exact r.escaped h step (live rv) same input rd mode scan pos
    rw [if_neg escape] at step
    rw [show activeFrame (tag::bs) = ReleaseConstantFields.frame (tag::bs) from by
      simp [activeFrame, escape]]
    exact r.literal h step (live rv) same input rd (mode ▸ scan : w 8 ≠ 0) escape

theorem Reader.scan (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (loop : LoopEntry text start reader)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  obtain ⟨repeat_, _⟩ := no_control (b := b) (by rw [family]; decide)
  have ext := no_extended (b := b) (by rw [family]; decide) (no_cf (by rw [family]; decide))
  have route : handler b = 87 := by rw [handler, if_neg repeat_, if_neg ext, family]; rfl
  have normal : Pending b := by unfold Pending; rw [route]; decide
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input scan normal
    ⟨rom.toRodata, rom.protectedTable⟩
  rw [route] at hit
  have mode := (keep.fields h repeat_ ext).1
  have large : ¬ hi b < 2 := by
    rw [hi, show rv.right b.toNat 4 = b.toNat / 16 from Nat.shiftRight_eq_div_pow _ 4, family]
    decide
  unfold fetched prepared at keep
  rw [if_neg repeat_, if_neg ext, if_neg large] at keep
  rw [physical dir current depth family]
  have pos : len-(b::bs).length+1 = len-bs.length := by
    have rem := input.remaining
    rw [List.length_cons] at rem ⊢
    omega
  exact r.peek loop h hit frame h.consumedOutside (h.afterHeader input)
    (keep 5 (by decide) (by omega) (by omega))
    ((keep 6 (by decide) (by omega) (by omega)).trans pos)
    mode scan
    (keep 12 (by decide) (by omega) (by omega))
    ((congrArg (·+1) (keep 16 (by decide) (by omega) (by omega))).trans pos)
    (keep 17 (by decide) (by omega) (by omega))

theorem Reader.preflight (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (loop : LoopEntry text start reader)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4000 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact r.scan headers loop entry ram h input scan rom family dir current _

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
