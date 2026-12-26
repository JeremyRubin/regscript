import WalkTruthWidth
import Link.StoreOrder

/-! The zero shortcut and the byte loop save the same continuation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}

structure Target (v w : Registers) (a : RAM) (n mid stop : Nat) : Prop where
  reader : w 8 = v 12
  sp : w 2 = base v
  slot : readLE a 8 (base v+8) = v 12+12*n
  splitPC : readLE a 8 (base v+16) = mid
  resume : readLE a 8 (base v+24) = stop

theorem Target.keep (data : Target v w a n mid stop) (held : Preserved w t) :
    Target v t a n mid stop :=
  ⟨(held 8 rfl).trans data.reader, (held 2 rfl).trans data.sp,
    data.slot, data.splitPC, data.resume⟩

theorem Target.stored (data : Target v w a n mid stop)
    (same : ∀ i, base v+8 ≤ i → i < base v+32 → z i = a i) :
    Target v w z n mid stop :=
  ⟨data.reader, data.sp,
    (read_same _ _ (fun i lo hi => same i lo (by omega))).trans data.slot,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.splitPC,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans data.resume⟩

def branchRAM (v : Registers) (n len mid stop : Nat) (yes : Bool) (a : RAM) :=
  if yes then save v n len mid stop a
  else save v n len stop stop (storeLE a 8 (v 12+16) mid)

theorem branchRAM.left :
    branchRAM v n len mid stop true a =
      storeLE (recordSlot v n len stop a) 8 (v 12+8) mid := rfl

theorem branchRAM.right :
    branchRAM v n len mid stop false a =
      storeLE (storeLE (recordSlot v n len stop a) 8 (v 12+16) mid) 8 (v 12+8) stop := by
  rw [branchRAM, if_neg (by decide)]
  dsimp only [save, recordSlot]
  rw [Link.store_order _ 8 (v 12+16) mid 4 _ len (by omega),
    Link.store_order _ 8 (v 12+16) mid 4 _ stop (by omega),
    Link.store_order _ 8 (v 12+16) mid 4 _ 0 (by omega)]

theorem Target.record (fields : Target v w a n mid stop)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) (k : Nat → Nat → Nat → Trace)
    {exit : Link.Exit}
    (rest : Link.Reaches domain (k len (v 12+12*n) stop) (recordSlot v n len stop a) exit) :
    Link.Reaches domain
      (.read 8 (rv.plus (w 8) 8) fun size =>
       .read 8 (rv.plus (w 2) 8) fun slot =>
       .write 4 (rv.plus slot 24) (rv.low size) <|
       .read 8 (rv.plus (w 2) 24) fun endPos =>
       .write 4 (rv.plus slot 28) (rv.low endPos) <|
       .write 4 (rv.plus slot 32) (rv.low 0) (k size slot endPos)) a exit := by
  have := stack.room
  have := stack.apart
  have := h.top
  have := h.room
  have := h.fits 2
  rw [fields.sp, fields.reader,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 24 = base v+24 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) limit ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) fields.slot ?_
  rw [show rv.plus (v 12+12*n) 24 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 32 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
    ((read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans fields.resume) ?_
  refine Link.Reaches.store (show rv.low stop = stop from Nat.mod_eq_of_lt (by omega)) ?_
  exact Link.Reaches.store (show rv.low 0 = 0 from rfl) rest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
