import CellWriteFrame

/-! For a register destination and a non-null deque pool, select
  between shadow and workspace storage using the preservation mask. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot ptr width shadow : Nat}
  {mask machine : Nat}

def loaded (op : Alu) (w : Registers) (d : Nat) :=
  put (put (put w 8 (op.plus (w 13) 0)) 13 d) 9 (op.plus (w 11) 0)

def tested (op : Alu) (w : Registers) (mask : Nat) :=
  let t := put (put w 11 mask) 14 (op.plus 0 1)
  let t := put t 18 (op.leftWord (t 14) (w 9))
  put t 11 (op.mask (t 18) mask)

structure Select (code : List Insn) (cell : Nat) : Prop where
  pool : ∀ op w, runSegment code op 4 (cell+8) w =
    .read 8 (op.plus (w 10) 344) fun d =>
      let t := loaded op w d
      if d = 0 then .tail (address (cell+38)) t else .tail (address (cell+12)) t
  check : ∀ op w, runSegment code op 5 (cell+12) w =
    .read 2 (op.plus (w 13) 1872) fun mask =>
      let t := tested op w mask
      if t 11 = 0 then .tail (address (cell+38)) t else .tail (address (cell+17)) t

structure Field (domain : Nat → Prop) (v : Registers) (m : RAM) (size addr val : Nat) : Prop where
  room : addr+size ≤ 2^64
  mapped : Mapped domain size addr
  outside : addr+size ≤ base v ∨ v 2 ≤ addr
  value : readLE m size addr = val

theorem Field.savedWord {size addr val : Nat} (data : Field domain v m size addr val)
    (stack : Stack domain v pc) : readLE (saved v m) size addr = val := by
  have := data.outside
  exact (read_same _ _ (fun k lo hi => saved.keep stack.room (by omega))).trans data.value

structure Request (domain : Nat → Prop) (v : Registers) (pc : Nat) (m : RAM)
    (machine d index p n mask : Nat) : Prop extends Stack domain v pc where
  target : v 10 = machine
  reg : v 11 = index
  data : v 12 = p
  len : v 13 = n
  small : index < 15
  bound : n ≤ 520
  pool : Field domain v m 8 (machine+344) d
  active : d ≠ 0
  preserve : Field domain v m 2 (d+1872) mask

structure Cell (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (machine d index p n : Nat) : Prop extends Frame domain v w pc m where
  len : w 8 = n
  reg : w 9 = index
  target : w 10 = machine
  data : w 12 = p
  pool : w 13 = d

theorem Select.load (code : Select (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (cell+8) (put v 2 (base v)) (saved v m))
    (args : Request domain v pc m machine d index p n mask) :
    ∃ w, Cell domain v w pc (saved v m) machine d index p n ∧
      Link.AtPC text domain s (fuel+4) (cell+12) w (saved v m) := by
  let r := put v 2 (base v)
  have keep (op : Alu) : Fixed r (loaded op r d) :=
    (((Fixed.refl _).put 8 _ (by decide)).put 13 _ (by decide)).put 9 _ (by decide)
  refine ⟨_, ⟨args.toStack.frame.move (keep rv), ?_, ?_, args.target, args.data, rfl⟩, ?_⟩
  · exact (show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (args.fits 13)).trans args.len
  · exact (show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (args.fits 11)).trans args.reg
  have := args.pool.room
  apply hit.then_segment image (by decide)
  rw [code.pool, show put v 2 (base v) 10 = machine from args.target,
    show rv.plus machine 344 = machine+344 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load args.pool.mapped (args.pool.savedWord args.toStack) ?_
  dsimp only
  rw [if_neg args.active]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
