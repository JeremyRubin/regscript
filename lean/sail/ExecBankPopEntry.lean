import ExecBankDispatch
import SourceSlotRead
import ExecBankPopCode

/-! A zero count returns false before the slot or its length are read.
  For a live bank the mode chooses either logical index zero or count-1. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start fuel id op pool lengths arena first count row : Nat}
  {b : ReleaseDirectory.Bank}

structure RowArgs (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (op pool row count : Nat) : Prop extends Frame domain v w pc m where
  machine : w 10 = v 10
  dst : w 13 = v 13
  mode : w 19 = op
  deques : w 8 = pool
  address : w 11 = row
  live : w 12 = count

private theorem rowFields (alu : Alu) (w : Registers) :
    rowRegs alu w 11 = alu.plus (w 8) (alu.minus (alu.left (w 11) 5) (alu.left (w 11) 3)) := rfl

private theorem rowArgs {alu : Alu} (data : BankOp.Active domain v w pc m id op pool)
    (place : rowRegs alu w 11 = row) :
    RowArgs domain v (put (rowRegs alu w) 12 count) pc m op pool row count := by
  refine ⟨?_, data.machine, data.dst, data.index, data.deques, place, rfl⟩
  unfold rowRegs
  iterate 5 refine Frame.put ?_ _ _ (by decide)
  exact data.toFrame

theorem Code.beginPop (code : Code (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+98) w m)
    (active : BankOp.Active domain v w pc m id op pool)
    (small : id < 64) (fits : pool+1592 ≤ 2^64)
    (data : SourceOp.Row domain m (pool+24 * id) arena b first count) :
    if count = 0 then PolicyOp.Answer text domain s v pc m false
    else ∃ t, RowArgs domain v t pc m op pool (pool+24 * id) count ∧
      Link.AtPC text domain s (fuel+4+2) (start+104) t m := by
  have := data.countBound
  have index := rowFields rv w
  rw [active.bank, active.deques, SourceOp.rowOffset small fits] at index
  have next := hit.then_tail image (by decide) (code.row rv w)
  let t := put (rowRegs rv w) 12 count
  have signed : rv.signed 32 count = count := if_pos (by omega)
  have arrive : Link.AtPC text domain s (fuel+4+2)
      (if count = 0 then start+71 else start+104) t m := by
    apply next.then_segment image (by decide)
    rw [code.test, index, show rv.plus (pool+24 * id) 12 = pool+24 * id+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.countEq ?_
    dsimp only
    rw [signed]
    change Link.Reaches _ (if count = 0 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have fields : RowArgs domain v t pc m op pool (pool+24 * id) count := rowArgs active index
  split
  · rename_i empty
    rw [if_pos empty] at arrive
    exact fields.toFrame.abort layout image arrive
  rename_i live
  rw [if_neg live] at arrive
  exact ⟨t, fields, arrive⟩

structure Current (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (op row first capacity count : Nat) : Prop extends Frame domain v w pc m where
  machine : w 10 = v 10
  dst : w 13 = v 13
  mode : w 19 = op
  address : w 11 = row
  left : w 12 = count-1
  head : w 16 = first
  cap : w 15 = capacity

theorem Current.temp {cap : Nat} (c : Current domain v w pc m op row first cap count) (i x : Nat)
    (ok : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 14 ∨ i = 17) :
    Current domain v (put w i x) pc m op row first cap count := by
  rcases ok with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨c.toFrame.put _ _ (by decide), c.machine, c.dst, c.mode, c.address, c.left, c.head, c.cap⟩

private theorem countDown (nonempty : count ≠ 0) (small : count ≤ 520000) :
    rv.plus count (2^64-1) = count-1 := by
  change (count+(2^64-1))%2^64 = _
  rw [show count+(2^64-1) = count-1+2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem fieldsEq (alu : Alu) (w : Registers) (l p o c f d : Nat) :
    let t := fields alu w l p o c f d
    t 12 = alu.plus (w 12) (2^64-1) ∧ t 16 = alu.signed 32 f ∧ t 15 = alu.signed 32 c ∧
    t 17 = alu.plus (w 19) (2^64-4) := ⟨rfl,rfl,rfl,rfl⟩

theorem Code.loadFields (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+104) w m)
    (args : RowArgs domain v w pc m op pool row count)
    (data : SourceOp.Row domain m row arena b first count) (nonempty : count ≠ 0)
    (fits : pool+1592 ≤ 2^64) (mapped : Mapped domain 1592 pool)
    (table : readLE m 8 (pool+1560) = lengths) (base : readLE m 8 (pool+1584) = arena) :
    ∃ t, Current domain v t pc m op row first b.capacity count ∧
      t 17 = rv.plus op (2^64-4) ∧ t 5 = lengths ∧ t 6 = arena ∧ t 7 = b.offset ∧
      t 14 = b.stride ∧ Link.AtPC text domain s (fuel+8) (start+112) t m := by
  have := data.room
  have := data.small
  have := data.cursor
  have saved (alu : Alu) :
      Frame domain v (fields alu w lengths arena b.offset b.capacity first b.stride) pc m := by
    unfold fields
    iterate 8 refine Frame.put ?_ _ _ (by decide)
    exact args.toFrame
  obtain ⟨left, head, cap, flag⟩ := fieldsEq rv w lengths arena b.offset b.capacity first b.stride
  rw [args.live, countDown nonempty data.countBound] at left
  rw [args.mode] at flag
  rw [show rv.signed 32 first = first from if_pos (by omega)] at head
  rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)] at cap
  refine ⟨_, ⟨saved rv, args.machine, args.dst, args.mode, args.address, left, head, cap⟩,
    flag, rfl, rfl, rfl, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.load, args.deques, args.address,
    show rv.plus pool 1560 = pool+1560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 0 = row from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 4 = row+4 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) table ?_
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) base ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i lo (by omega)) data.offset ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.capacity ?_
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.start ?_
  exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.stride
    (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
