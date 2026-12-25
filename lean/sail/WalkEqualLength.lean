import WalkEqual

/-! The escape tag consumes one length byte. Lengths already
  representable inline must fail before any literal bytes are skipped. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Equality

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

def longLiteral : List UInt8 → Option Wire.Frame
  | [] => none
  | width :: rest => if width.toNat < 127 then none else literal [255,width] width.toNat rest

theorem at_seven (n : Nested layout domain v pc u m w a) (h : Caller domain v pc p len) :
    rv.plus (w 2) 7 = layout.bottom v+7 := by
  rw [n.sp]
  exact Nat.mod_eq_of_lt (by
    have := layout.top h
    have := h.top
    have := h.fits 2
    have : layout.size = 32 := rfl
    omega)

private theorem Reader.minimum (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+25) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+495))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) (zero : w 10 = 0)
    (field : readLE a 1 (layout.bottom v+7) = b.toNat) :
    OperandStep text domain s v pc p len m (longLiteral (b::bs)) := by
  let t := put (put w 11 b.toNat) 12 127
  have next : Nested layout domain v pc u m t a :=
    (n.write 11 b.toNat (by decide)).write 12 127 (by decide)
  have step : Link.AtPC text domain s (fuel+3)
      (if b.toNat < 127 then site+32 else site+28) t a := by
    apply hit.then_segment r.leaf.toImage (by decide)
    rw [r.code.minimal, at_seven n h, show rv.plus 0 127 = 127 by rfl]
    have := layout.below h
    have := layout.top h
    have := h.top
    have := h.room
    have : layout.size = 32 := rfl
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) field ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  rw [longLiteral]
  split
  · rename_i short
    rw [if_pos short] at step
    exact r.finish h step next link zero
  rename_i wide
  rw [if_neg wide] at step
  exact r.span h step next link input rd rfl

theorem Reader.long (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+18) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+495))
    (input : OperandReader (v 12) p len a bs) (rd : w 8 = v 12) :
    OperandStep text domain s v pc p len m (longLiteral bs) := by
  have setup := r.code.extended rv w
  rw [Replay.direct_call r.code.size] at setup
  have call := hit.then_tail r.leaf.toImage (by decide) setup
  have args : Nested layout domain v pc u m (put (extended rv w) 1 (address (site+22))) a := by
    unfold extended
    iterate 3 refine Nested.write ?_ _ _ (by decide)
    exact n
  have arg : rv.plus (w 8) 0 = v 12 := by rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  obtain ⟨t, abi, live, status, back, rest⟩ := args.byte r.leaf call (next := site+22)
    rfl arg (at_seven n h) (layout.inner h (by decide) (by decide)) h input
  have check := r.code.valid rv t
  have reg : t 8 = v 12 := (abi 8 rfl).trans rd
  have valid (op : Alu) :
      put (put t 11 (op.plus (t 10) 0)) 10 (op.plus 0 0) 11 = op.plus (t 10) 0 := rfl
  dsimp only at check
  rw [valid, status] at check
  cases bs with
  | nil =>
    rw [if_pos (by rfl)] at check
    have next := back.then_tail r.leaf.toImage (by decide) check
    exact r.finish h next ((live.write 11 _ (by decide)).write 10 _ (by decide)) link rfl
  | cons width tail =>
    rw [if_neg (by change ¬ rv.plus 1 0 = 0; decide)] at check
    have next := back.then_tail r.leaf.toImage (by decide) check
    refine r.minimum h next ((live.write 11 _ (by decide)).write 10 _ (by decide)) link
      rest reg rfl ?_
    exact read_store _ _ _ _ width.toNat_lt

end Equality

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
