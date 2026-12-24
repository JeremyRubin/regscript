import BaseSkip

/-! Use the same byte reader and output slot argument at all five
  call sites. The caller tests for failure before loading the output. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def byteArgs (op : Alu) (w : Registers) (dst : Nat) :=
  put (put w 11 (op.plus (w 2) dst)) 10 (op.plus (w 8) 0)

structure ReadByte (code : List Insn) (l : Site) (off dst : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 (l.start+off) w =
    runSegment code op 2 (l.start+off+2) (byteArgs op w dst)
  call : Replay.callTarget code (l.start+off+2) = some (address l.byte)
  test : ∀ w, runSegment code rv 1 (l.start+off+4) w =
    if w 10 = 0 then .tail (address (l.start+78)) w else .tail (address (l.start+off+5)) w

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel off dst : Nat}
  {s : Cpu} {m a : RAM} {text : List Nat} {l : Site} {bs : List UInt8} {b : UInt8}

theorem Active.localByte (h : Active v m w a) (r : Resources domain v p len pc) (low : dst < 16) :
    Active v m w (operandByteRAM (v 10) (base v+dst) len (b::bs) a) := by
  have := r.top
  have after := h.advance (bs := b::bs) (k := 1) r
  refine ⟨h.toLive, fun i away cursor => (store_outside _ _ _ _ _ ?_).trans
    (after.kept i away cursor), fun i lo hi => (store_outside _ _ _ _ _ ?_).trans
    (after.intact i lo hi)⟩ <;> omega

theorem ReadByte.run (code : ReadByte (loadLinked text 0) l off dst)
    (leaf : Link.Leaf text l.byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (l.start+off) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (low : dst < 16) :
    match bs with
    | [] => Done text domain s l v m p len none
    | b::rest => ∃ u out, Active v m u out ∧ OperandReader (v 10) p len out rest ∧
        readLE out 1 (base v+dst) = b.toNat ∧
        Link.AtPC text domain s (fuel+17) (l.start+off+5) u out := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail leaf.toImage (by decide) setup
  have args : Active v m (put (byteArgs rv w dst) 1 (address (l.start+off+4))) a := by
    unfold byteArgs
    repeat first | exact h | refine Active.write ?_ _ _ (by decide)
  cases bs with
  | nil =>
    obtain ⟨u, abi, zero, next⟩ := operand_eof leaf first (pc := l.start+off+4) rfl
      (h.arg r) r.header input
    have branch := code.test u
    rw [if_pos zero] at branch
    exact ⟨_, u, a, args.resume abi, zero, next.then_tail leaf.toImage (by decide) branch⟩
  | cons b rest =>
    have := r.top
    have := r.fits 2
    have := r.reader
    have := r.bytes
    have output : rv.plus (w 2) dst = base v+dst := by
      rw [h.sp]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨u, abi, one, next, tail, field⟩ := operand_byte leaf first
      (pc := l.start+off+4) rfl (h.arg r) output r.header r.program input (by omega)
      (by omega) (by omega)
    have branch := code.test u
    rw [if_neg (by omega)] at branch
    exact ⟨u, _, (args.resume abi).localByte (b := b) (bs := rest) r low, tail, field,
      next.then_tail leaf.toImage (by decide) branch⟩

structure Count (code : List Insn) (l : Site) (off dst : Nat) : Prop extends ReadByte code l off dst where
  load : ∀ op w, runSegment code op 2 (l.start+off+5) w =
    .read 1 (op.plus (w 2) dst) fun n => .tail (address (l.start+74)) (put w 11 n)

theorem Count.run (code : Count (loadLinked text 0) l off dst) (tail : Skip (loadLinked text 0) l)
    (byte : Link.Leaf text l.byte rsByteBytes) (take : Link.Leaf text l.take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+off) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (low : dst < 16) :
    Done text domain s l v m p len (counted bs) := by
  have next := code.toReadByte.run byte hit h r input low
  cases bs with
  | nil => exact next
  | cons b rest =>
    obtain ⟨u, out, live, data, field, path⟩ := next
    have := r.top
    have := r.fits 2
    have last : Link.AtPC text domain s (fuel+19) (l.start+74) (put u 11 b.toNat) out := by
      apply path.then_segment byte.toImage (k := 2) (by decide)
      rw [code.load, live.sp,
        show rv.plus (base v) dst = base v+dst from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.load (fun i lo hi => r.stack i (by omega) (by omega)) field
        (Link.Reaches.tail _ _ _ _)
    exact tail.run take last (live.write 11 _ (by decide)) r data rfl

structure Equality (code : List Insn) (l : Site) : Prop where
  tag : ReadByte code l 60 12
  compare : ∀ op w, runSegment code op 3 (l.start+65) w =
    .read 1 (op.plus (w 2) 12) fun n =>
      let t := put (put w 10 n) 11 (op.plus 0 255)
      if n = op.plus 0 255 then .tail (address (l.start+82)) t else .tail (address (l.start+68)) t
  done : ∀ op w, runSegment code op 2 (l.start+68) w =
    .tail (address (l.start+78)) (put w 10 (op.plus 0 1))
  count : Count code l 82 11

theorem Equality.run (code : Equality (loadLinked text 0) l) (tail : Skip (loadLinked text 0) l)
    (byte : Link.Leaf text l.byte rsByteBytes) (take : Link.Leaf text l.take rsTakeBytes)
    (hit : Link.AtPC text domain s fuel (l.start+60) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) :
    Done text domain s l v m p len (suffix (.special (.equal 255)) bs) := by
  have next := code.tag.run byte hit h r input (by decide)
  rw [suffix_equal]
  cases bs with
  | nil => exact next
  | cons b rest =>
    obtain ⟨u, out, live, data, field, path⟩ := next
    have := r.top
    have := r.fits 2
    let t := put (put u 10 b.toNat) 11 255
    have active : Active v m t out :=
      (live.write 10 b.toNat (by decide)).write 11 255 (by decide)
    have branch : Link.AtPC text domain s (fuel+20)
        (if b = 255 then l.start+82 else l.start+68) t out := by
      apply path.then_segment byte.toImage (k := 3) (by decide)
      rw [code.compare, live.sp,
        show rv.plus (base v) 12 = base v+12 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => r.stack i (by omega) (by omega)) field ?_
      dsimp only
      rw [show rv.plus 0 255 = (255 : UInt8).toNat by rfl]
      simp only [UInt8.toNat_inj]
      split <;> exact Link.Reaches.tail _ _ _ _
    dsimp only
    split
    · rename_i long
      rw [if_pos long] at branch
      exact code.count.run tail byte take branch active r data (by decide)
    rename_i short
    rw [if_neg short] at branch
    exact ⟨_, _, out, active.write 10 1 (by decide), ⟨rfl, data⟩,
      branch.then_tail byte.toImage (by decide) (code.done rv _)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
