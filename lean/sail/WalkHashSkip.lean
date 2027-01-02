import WalkSpecial
import WalkShared

/-! PATH and CHAIN inspect the first operand without advancing the
reader. A truncated prefix still goes through the ordinary length check. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def peekArgs (op : Alu) (w : Registers) (n : Nat) :=
  put (put w 5 (op.plus (w 5) (w 6))) 10 (op.signed 8 n)

def chainArgs (op : Alu) (w : Registers) (n : Nat) :=
  put (peekArgs op w n) 11 (op.plus 0 (2^64-17))

def chainCount (op : Alu) (w : Registers) :=
  let tag := op.mask (w 10) 255
  let bits := op.left tag 57
  let q := op.right bits 61
  put (put (put (put w 10 tag) 10 bits) 10 q) 11 (op.plus q 4)

structure HashSkip (text : List Nat) (start : Nat) (l : Base.Site) : Prop where
  tail : TailTake text start l.take
  args : ∀ op w, runSegment (loadLinked text 0) op 1 (start+541) w =
    .tail (address (start+542)) (put w 10 (op.plus (w 12) 0))
  path : ∀ w, runSegment (loadLinked text 0) rv 1 (start+536) w =
    if w 6 ≥ w 7 then .tail (address (start+540)) w else .tail (address (start+537)) w
  pathTag : ∀ op w, runSegment (loadLinked text 0) op 3 (start+537) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun n =>
      if op.signedKey (op.signed 8 n) < op.signedKey 0 then
        .tail (address (start+627)) (peekArgs op w n)
      else .tail (address (start+540)) (peekArgs op w n)
  pathLong : ∀ op w, runSegment (loadLinked text 0) op 1 (start+540) w =
    .tail (address (start+541)) (put w 11 (op.plus 0 5))
  pathShort : ∀ op w, runSegment (loadLinked text 0) op 2 (start+627) w =
    .tail (address (start+541)) (put w 11 (op.plus 0 4))
  chain : ∀ w, runSegment (loadLinked text 0) rv 1 (start+524) w =
    if w 6 ≥ w 7 then .tail (address (start+557)) w else .tail (address (start+525)) w
  chainTag : ∀ op w, runSegment (loadLinked text 0) op 4 (start+525) w =
    .read 1 (op.plus (op.plus (w 5) (w 6)) 0) fun n =>
      if op.signedKey (op.plus 0 (2^64-17)) < op.signedKey (op.signed 8 n) then
        .tail (address (start+557)) (chainArgs op w n)
      else .tail (address (start+529)) (chainArgs op w n)
  chainShort : ∀ op w, runSegment (loadLinked text 0) op 5 (start+529) w =
    .tail (address (start+541)) (chainCount op w)
  call : BaseCall (loadLinked text 0) (start+557) l true
  check : ∀ w, runSegment (loadLinked text 0) rv 1 (start+561) w =
    .tail (address (start+154)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len start addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {b x : UInt8} {l : Base.Site}

theorem HashSkip.take (code : HashSkip text start l)
    (hit : Link.AtPC text domain s fuel (start+541) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) {k : Nat} (width : w 11 = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k bs) := by
  have first := hit.then_tail code.tail.leaf.toImage (by decide) (code.args rv _)
  refine code.tail.run first (frame.write 10 _ (by decide)) h input same ?_ width
  change rv.plus (w 12) 0 = v 12
  rw [rd]
  exact Nat.mod_eq_of_lt (h.fits 12)

theorem peekRange (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a (x::bs))
    (regs : PeekRegs w p (len-(x::bs).length) len) :
    ¬w 6 ≥ w 7 ∧ Mapped domain 1 (rv.plus (rv.plus (w 5) (w 6)) 0) ∧
      readLE a 1 (rv.plus (rv.plus (w 5) (w 6)) 0) = x.toNat := by
  have := input.remaining
  have := input.range
  obtain ⟨r, pos, end_⟩ := regs
  rw [r,pos,end_]
  have addr : rv.plus p (len-(x::bs).length) = p+(len-(x::bs).length) :=
    Nat.mod_eq_of_lt (by simp only [List.length_cons] at *; omega)
  rw [addr, show rv.plus (p+(len-(x::bs).length)) 0 = p+(len-(x::bs).length)
    from Nat.mod_eq_of_lt (by simp only [List.length_cons] at *; omega)]
  refine ⟨?_, fun i lo hi => h.program i ?_ ?_, input.head⟩
  all_goals simp only [List.length_cons] at *; omega

def pathWidth (bs : List UInt8) := if bs.headD 0 ≥ 128 then 4 else 5

theorem HashSkip.scanPath (code : HashSkip text start l)
    (hit : Link.AtPC text domain s fuel (start+536) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) (regs : PeekRegs w p (len-bs.length) len) :
    OperandStep text domain s v pc p len m (Wire.fixed (pathWidth bs) bs) := by
  have image := code.tail.leaf.toImage
  have test := code.path w
  cases bs with
  | nil =>
    rw [if_pos (by rw [regs.2.1,regs.2.2]; simp)] at test
    have first := hit.then_tail image (by decide) test
    exact code.take (first.then_tail image (by decide) (code.pathLong rv _))
      (frame.write 11 _ (by decide)) h input same rd rfl
  | cons x xs =>
    obtain ⟨present, room, tag⟩ := peekRange h input regs
    rw [if_neg present] at test
    have first := hit.then_tail image (by decide) test
    have sign : rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0 ↔ x ≥ 128 :=
      (show ∀ i : Fin 256, rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔
        UInt8.ofFin i ≥ 128 by decide +kernel) x.toFin
    have next : Link.AtPC text domain s (fuel+1+3) (if x ≥ 128 then start+627 else start+540)
        (peekArgs rv w x.toNat) a := by
      apply first.then_segment image (by decide)
      rw [code.pathTag]
      refine Link.Reaches.load room tag ?_
      simp only [sign]
      split <;> exact Link.Reaches.tail _ _ _ _
    have live : Frame domain v pc (peekArgs rv w x.toNat) a :=
      (frame.write 5 _ (by decide)).write 10 _ (by decide)
    rw [pathWidth, List.headD_cons]
    split
    · next short =>
        rw [if_pos short] at next
        exact code.take (next.then_tail image (by decide) (code.pathShort rv _))
          (live.write 11 _ (by decide)) h input same rd rfl
    next long =>
      rw [if_neg long] at next
      exact code.take (next.then_tail image (by decide) (code.pathLong rv _))
        (live.write 11 _ (by decide)) h input same rd rfl

theorem pathPhysical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 7) :
    ReleaseRange.physical Extensions.reader dir current depth b bs =
      Wire.fixed (pathWidth bs) bs := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have mem : b.toNat / 16 ∈ [0, 4, 7, 9, 10, 12, 15] := by rw [family]; decide
  rw [ReleaseRange.physical, Extensions.reader, ordinary_opcode mem (no_cf (by rw [family]; decide))]
  simp only [Extensions.Packing.scan_ordinary mem, family, pathWidth]
  by_cases short : bs.headD 0 ≥ 128
  · simp only [short, and_true, ↓reduceIte]
    cases Wire.fixed 4 bs <;> rfl
  simp only [short, and_false, ↓reduceIte]
  cases ok : Wire.fixed 5 bs <;>
    simp [ReleaseControl.frame, family, c, d, e, branch, Wire.frame, ok] <;> rfl

def chainFrame (bs : List UInt8) :=
  if Extensions.shortChain (bs.headD 0) then
    Wire.fixed (4 + (bs.headD 0).toNat / 16 % 8) bs
  else Wire.vector 4 bs

theorem chainPhysical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 14) :
    ReleaseRange.physical Extensions.reader dir current depth b bs = chainFrame bs := by
  have empty : Extensions.opcode b [] = some .chain ∧ b.toNat / 16 ≠ 11 ∧ b.toNat / 16 ≠ 13 :=
    (show ∀ i : Fin 256, let h := UInt8.ofFin i
      h.toNat / 16 = 14 → Extensions.opcode h [] = some .chain ∧
      h.toNat / 16 ≠ 11 ∧ h.toNat / 16 ≠ 13 by decide +kernel) b.toFin family
  have op : Extensions.opcode b bs = some .chain := by
    simpa [Extensions.opcode, empty.2.1, empty.2.2] using empty.1
  rw [ReleaseRange.physical, Extensions.reader, op]
  have eq : Extensions.Opcode.chain.frame (b.toNat%16) bs = chainFrame bs := by
    cases bs with
    | nil => rfl
    | cons x xs =>
      by_cases short : Extensions.shortChain x = true
      · simp [Extensions.Opcode.frame, Extensions.chainWidth, chainFrame, short]
      cases count : xs[3]? <;>
        simp [Extensions.Opcode.frame, Extensions.chainWidth, chainFrame, short, Wire.vector, count]
  simp only [eq]
  cases chainFrame bs <;> rfl

theorem HashSkip.longChain (code : HashSkip text start l)
    (scanner : Base.Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel (start+557) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m (Wire.vector 4 bs) := by
  obtain ⟨_, _, _, live, changed, out, back⟩ := code.call.run scanner hit frame h
    input (rom.keep same).toRodata rom.safe rd (b := 0xe0) rfl (by decide)
  have status := back.then_tail code.tail.leaf.toImage (by decide) (code.check _)
  exact out.step (changed.trans same) (fun _ => code.tail.exit_.packed status live)

theorem chainSize (x : UInt8) :
    chainCount rv (chainArgs rv w x.toNat) 11 = 4 + x.toNat / 16 % 8 :=
  (show ∀ i : Fin 256, rv.plus
    (rv.right (rv.left (rv.mask (rv.signed 8 i.val) 255) 57) 61) 4 =
    4 + i.val / 16 % 8 by decide +kernel) x.toFin

theorem HashSkip.scanChain (code : HashSkip text start l)
    (scanner : Base.Scanner text bytes addr l)
    (hit : Link.AtPC text domain s fuel (start+524) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rd : w 12 = v 12) (regs : PeekRegs w p (len-bs.length) len)
    (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m (chainFrame bs) := by
  have image := code.tail.leaf.toImage
  have test := code.chain w
  cases bs with
  | nil =>
    rw [if_pos (by rw [regs.2.1,regs.2.2]; simp)] at test
    exact code.longChain scanner (hit.then_tail image (by decide) test) frame h input same rd rom
  | cons x xs =>
    obtain ⟨present, room, tag⟩ := peekRange h input regs
    rw [if_neg present] at test
    have first := hit.then_tail image (by decide) test
    have sign : rv.signedKey (rv.plus 0 (2^64-17)) < rv.signedKey (rv.signed 8 x.toNat) ↔
        Extensions.shortChain x = false :=
      (show ∀ i : Fin 256, rv.signedKey (rv.plus 0 (2^64-17)) <
        rv.signedKey (rv.signed 8 i.val) ↔ Extensions.shortChain (UInt8.ofFin i) = false
          by decide +kernel) x.toFin
    have next : Link.AtPC text domain s (fuel+1+4)
        (if Extensions.shortChain x then start+529 else start+557)
        (chainArgs rv w x.toNat) a := by
      apply first.then_segment image (by decide)
      rw [code.chainTag]
      refine Link.Reaches.load room tag ?_
      simp only [sign]
      cases Extensions.shortChain x <;> exact Link.Reaches.tail _ _ _ _
    have live : Frame domain v pc (chainArgs rv w x.toNat) a := by
      unfold chainArgs peekArgs
      iterate 3 refine Frame.write ?_ _ _ (by decide)
      exact frame
    rw [chainFrame, List.headD_cons]
    split
    · next short =>
        rw [if_pos short] at next
        have counted := next.then_tail image (by decide) (code.chainShort rv _)
        refine code.take counted ?_ h input same rd (chainSize x)
        unfold chainCount
        iterate 4 refine Frame.write ?_ _ _ (by decide)
        exact live
    next long =>
      rw [if_neg long] at next
      exact code.longChain scanner next live h input same rd rom

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
