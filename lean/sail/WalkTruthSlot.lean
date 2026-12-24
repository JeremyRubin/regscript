import WalkTruthWidth
import Link.StoreOrder

/-! The zero shortcut stores the two range words in the reverse
  order. Both branches leave the same saved slot. The false arm
  additionally advances the cursor to the split. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}

structure Target (v w : Registers) (n mid stop : Nat) : Prop where
  reader : w 11 = v 12
  slot : w 12 = v 12+12*n+24
  splitPC : w 8 = mid
  resume : w 9 = stop

theorem Target.keep (data : Target v w n mid stop) (held : Retains w t) :
    Target v t n mid stop :=
  ⟨held.reader.trans data.reader, held.slot.trans data.slot,
    (held.saved 8 rfl).trans data.splitPC, (held.saved 9 rfl).trans data.resume⟩

def record (v : Registers) (n len stop : Nat) (a : RAM) :=
  let p := v 12+12*n
  storeLE (storeLE (storeLE a 4 (p+24) len) 4 (p+28) stop) 4 (p+32) 0

def branchRAM (v : Registers) (n len mid stop : Nat) (yes : Bool) (a : RAM) :=
  if yes then save v n len mid stop a
  else save v n len stop stop (storeLE a 8 (v 12+16) mid)

theorem branchRAM.left :
    branchRAM v n len mid stop true a =
      storeLE (record v n len stop a) 8 (v 12+8) mid := rfl

theorem branchRAM.right :
    branchRAM v n len mid stop false a =
      storeLE (storeLE (record v n len stop a) 8 (v 12+16) mid) 8 (v 12+8) stop := by
  rw [branchRAM, if_neg (by decide)]
  dsimp only [save, record]
  rw [Link.store_order _ 8 (v 12+16) mid 4 _ len (by omega),
    Link.store_order _ 8 (v 12+16) mid 4 _ stop (by omega),
    Link.store_order _ 8 (v 12+16) mid 4 _ 0 (by omega)]

theorem TruthCode.skipZero (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+670) w a)
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) :
    Link.AtPC text domain s (fuel+4) (start+674) (put w 10 len) (record v n len stop a) := by
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.skip, fields.slot, fields.reader, fields.resume,
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) limit ?_
  rw [show rv.plus (v 12+12*n+24) 0 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n+24) 4 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n+24) 8 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.low stop = stop from Nat.mod_eq_of_lt (by omega)) ?_
  refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
  refine Link.Reaches.store (show rv.low 0 = 0 from rfl) ?_
  rw [Link.store_order _ 4 _ stop 4 _ len (by omega)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
