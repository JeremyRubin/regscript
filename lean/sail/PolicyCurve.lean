import PolicyCurveID
import BaseByte

/-! Read a curve width and either decode its ID or skip six integers. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def scaled (op : Alu) (w : Registers) :=
  let two := op.left (w 10) 1
  let eight := op.left (w 10) 3
  put (put (put w 11 two) 10 eight) 11 (op.minus eight two)

structure Curve (text : List Nat) (start byte compact : Nat) : Prop where
  id : CurveID text start compact
  leaf : Link.Leaf text byte rsByteBytes
  args : ∀ op w, runSegment (loadLinked text 0) op 4 (start+26) w =
    runSegment (loadLinked text 0) op 2 (start+28) (saveArgs op w 7)
  call : Replay.callTarget (loadLinked text 0) (start+28) = some (address byte)
  test : ∀ w, runSegment (loadLinked text 0) rv 1 (start+30) w =
    if w 10 = 0 then .tail (address (start+61)) w else .tail (address (start+31)) w
  width : ∀ op w, runSegment (loadLinked text 0) op 2 (start+31) w =
    .read 1 (op.plus (w 2) 7) fun k =>
      let t := put w 10 k
      if k = 0 then .tail (address (start+51)) t else .tail (address (start+33)) t
  scale : ∀ op w, runSegment (loadLinked text 0) op 4 (start+33) w =
    .tail (address (start+49)) (scaled op w)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {compact take byte s0 : Nat} {b : UInt8}

private theorem scaled_length (width : w 10 = b.toNat) : scaled rv w 11 = 6*b.toNat := by
  have val (op : Alu) : scaled op w 11 = op.minus (op.left (w 10) 3) (op.left (w 10) 1) := rfl
  rw [val, width]
  exact (show ∀ i : Fin 256, rv.minus (rv.left i.val 3) (rv.left i.val 1) = 6 * i.val
    by decide +kernel) b.toFin

private theorem Curve.explicit (code : Curve text start byte compact)
    (tail : Skip text start take) (hit : Link.AtPC text domain s fuel (start+33) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (width : w 10 = b.toNat) (nz : b ≠ 0) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed 6 kind (b::bs)) := by
  have step := hit.then_tail tail.image (by decide) (code.scale rv w)
  have live (op : Alu) : Active v m (scaled op w) a := by
    unfold scaled
    iterate 3 refine Active.write ?_ _ _ (by decide)
    exact h
  have result := tail.payload step (live rv) r input (scaled_length width)
  have nonzero : (b != 0) = true := bne_iff_ne.mpr nz
  simp only [Wire.CPolicyFrame.framed, nonzero, ↓reduceIte]
  exact result.prefix (pre := [kind,b])

private theorem Curve.select (code : Curve text start byte compact)
    (tail : Skip text start take) (hit : Link.AtPC text domain s fuel (start+31) w a)
    (h : Active v m w a) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (out : readLE a 1 (base v+7) = b.toNat) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed 6 kind (b::bs)) := by
  have step : Link.AtPC text domain s (fuel+2) (if b.toNat = 0 then start+51 else start+33)
      (put w 10 b.toNat) a := by
    have := r.top
    have := r.fits 2
    apply hit.then_segment tail.image (by decide)
    rw [code.width, h.sp, show rv.plus (base v) 7 = base v+7 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => r.stack i (by omega) (by omega)) out ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases zero : b = 0
  · subst b
    rw [if_pos (show (0 : UInt8).toNat = 0 from rfl)] at step
    exact code.id.run tail.toExit step (h.write 10 _ (by decide)) r input
  have nz : b.toNat ≠ 0 := fun eq => zero (UInt8.toNat_inj.mp eq)
  rw [if_neg nz] at step
  exact code.explicit tail step (h.write 10 _ (by decide)) r input rfl zero

theorem Curve.run (code : Curve text start byte compact)
    (tail : Skip text start take) (hit : Link.AtPC text domain s fuel (start+26) w a)
    (h : Active v m w a s0) (r : Resources domain v p len pc)
    (input : OperandReader (v 10) p len a bs) (rd : w 10 = v 10) :
    Done text domain s v pc p len m (Wire.CPolicyFrame.framed 6 kind bs) := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail tail.image (by decide) setup
  have args := (saveArgs.live h r rd 7).write 1 (address (start+30)) (by decide)
  cases bs with
  | nil =>
    obtain ⟨t, abi, zero, back⟩ := operand_eof code.leaf call (pc := start+30) rfl rd r.header input
    have test := code.test t
    rw [if_pos zero] at test
    exact tail.reject (back.then_tail tail.image (by decide) test) (args.resume abi) r
  | cons b rest =>
    have := r.top
    have := r.fits 2
    have := r.reader
    have := r.bytes
    have dst : rv.plus (w 2) 7 = base v+7 := by
      rw [h.sp]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨t, abi, one, back, suffix, value⟩ := operand_byte code.leaf call
      (pc := start+30) rfl rd dst r.header r.program input (by omega) (by omega) (by omega)
    have test := code.test t
    rw [if_neg (by omega)] at test
    exact code.select tail (back.then_tail tail.image (by decide) test)
      ((args.resume abi).localByte (b := b) (bs := rest) r (by decide)) r suffix value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
