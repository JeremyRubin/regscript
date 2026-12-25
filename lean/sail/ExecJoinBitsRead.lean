import ExecJoinBitsReadLength

/-! The scanned JOIN_BITS payload supplies two bytes after its operands.
  The linked reads update only the reader position and the final two
  scratch slots. In particular, both input descriptors remain intact. -/
namespace RegScript.RV64.SailProof.BaseOp.JoinRead

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel byte operand p len highLen lowLen : Nat}
  {shift width : UInt8} {rest : List UInt8}

theorem run (code : JoinRead (loadLinked text 0) start byte operand)
    (layout : Layout (loadLinked text 0) start) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+184) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (apart : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m (shift::width::rest))
    (high : readLE m 8 (base v+544) = highLen) (low : readLE m 8 (base v+24) = lowLen) :
    if w 10 = 0 ∨ 8 < highLen ∨ 8 < lowLen ∨ 64 < shift.toNat then
      ∃ a, JoinScratch v a m ∧ PolicyOp.Answer text domain s v pc a false
    else ∃ a u n, JoinScratch v a m ∧ OperandReader (v 11) p len a rest ∧
      ByteCaller domain v u pc a ∧ u 11 = shift.toNat ∧
      readLE a 1 (base v+1583) = width.toNat ∧ Link.AtPC text domain s n (start+207) u a := by
  have image := leaf.toImage
  have test := code.lengths layout image hit active mapped high low
  by_cases rejected : w 10 = 0 ∨ 8 < highLen ∨ 8 < lowLen
  · rw [if_pos rejected] at test
    rw [if_pos (by omega)]
    exact ⟨m, fun _ _ _ => rfl, test⟩
  rw [if_neg rejected] at test
  obtain ⟨_, left, next⟩ := test
  have := active.stack.top
  have := active.stack.fits 2
  let z := readRAM v 1568 len (shift::width::rest) m
  let a := readRAM v 1583 len (width::rest) z
  obtain ⟨u, first, back⟩ := code.shift.run leaf next left (by decide) above header (fun _ => wire) input
  have present := code.present u
  rw [show u 10 = 1 from first.result, if_neg (by decide)] at present
  have tail : OperandReader (v 11) p len z (width::rest) :=
    readRAM.tail input (by omega) (by omega)
  obtain ⟨r, last, atLast⟩ := code.width.run leaf (back.then_tail image (by decide) present)
    first.toByteCaller (by decide) above header (fun _ => wire) tail
  have same : JoinScratch v a m := by
    intro i tmp rd
    unfold a z
    rw [readRAM.keep _ (by omega) rd, readRAM.keep _ (by omega) rd]
  have step : readLE a 1 (base v+1568) = shift.toNat := by
    refine (read_same _ _ ?_).trans (show readLE z 1 (base v+1568) = shift.toNat from readRAM.value)
    exact fun i lo hi => readRAM.keep i (by omega) (by omega)
  obtain ⟨t, live, zero, checked⟩ := code.last.step image atLast last.toByteCaller
  rw [show r 10 = 1 from last.result, if_neg (by decide)] at checked
  let q := put (put t 11 shift.toNat) 12 (rv.plus 0 64)
  have limit : Link.AtPC text domain s (fuel+47)
      (if 64 < shift.toNat then start+826 else start+207) q a := by
    apply checked.then_segment image (k := 3) (by decide)
    rw [code.limit, live.sp,
      show rv.plus (base v) 1568 = base v+1568 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) step ?_
    change Link.Reaches domain (if 64 < shift.toNat then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have held : ByteCaller domain v q pc a := (live.temp 11 _ (by decide)).temp 12 _ (by decide)
  by_cases long : 64 < shift.toNat
  · rw [if_pos long] at limit
    rw [if_pos (by omega)]
    exact ⟨a, same, held.failed layout image limit zero⟩
  rw [if_neg long] at limit
  rw [if_neg (by omega)]
  exact ⟨a, q, _, same, readRAM.tail tail (by omega) (by omega), held, rfl, readRAM.value, limit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.JoinRead
