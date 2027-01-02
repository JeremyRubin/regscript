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

structure Target (v w : Registers) (n mid stop : Nat) : Prop where
  reader : w 9 = v 12
  sp : w 2 = base v
  slot : w 21 = v 12+12*n
  splitPC : w 19 = mid
  resume : w 20 = stop

theorem Target.keep (data : Target v w n mid stop) (held : Preserved w t) :
    Target v t n mid stop :=
  ⟨(held 9 rfl).trans data.reader, (held 2 rfl).trans data.sp,
    (held 21 rfl).trans data.slot, (held 19 rfl).trans data.splitPC, (held 20 rfl).trans data.resume⟩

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

theorem Target.record (fields : Target v w n mid stop)
    (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) (k : Nat → Trace)
    {exit : Link.Exit}
    (rest : Link.Reaches domain (k len) (recordSlot v n len stop a) exit) :
    Link.Reaches domain
      (.read 8 (rv.plus (w 9) 8) fun size =>
       .write 4 (rv.plus (w 21) 24) (rv.low size) <|
       .write 4 (rv.plus (w 21) 28) (rv.low (w 20)) <|
       .write 4 (rv.plus (w 21) 32) (rv.low 0) (k size)) a exit := by
  have := stack.room
  rw [fields.reader, fields.slot, fields.resume,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) limit ?_
  rw [show rv.plus (v 12+12*n) 24 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 32 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
  refine Link.Reaches.store (show rv.low stop = stop from Nat.mod_eq_of_lt (by omega)) ?_
  exact Link.Reaches.store (show rv.low 0 = 0 from rfl) rest

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
