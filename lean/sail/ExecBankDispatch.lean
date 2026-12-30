import ExecBankFrame

/-! Bank handlers dispatch through the linked read-only table after checking
  the selected bank against the live pool. The pool count fits a signed load. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc start fuel addr id op pool count : Nat}

def arm : Nat → Nat
  | 0 | 6 => 26
  | 1 | 2 => 131
  | 3 | 4 => 98
  | 5 => 168
  | _ => 146

def slot (op : Nat) := 0x19ab4 + 4 * op

structure Target (domain : Nat → Prop) (m : RAM) (start op : Nat) : Prop where
  mapped : Mapped domain 4 (slot op)
  word : readLE m 4 (slot op) = address (start+arm op)
  small : address (start+arm op) < 2^31

theorem Target.ofData (rom : Link.Rodata domain 0x19890 bytes m)
    (within : 548 + 4*op + 4 ≤ bytes.length)
    (word : readLE (Link.dataBytes bytes) 4 (548 + 4*op) = address (start+arm op))
    (small : address (start+arm op) < 2^31) : Target domain m start op := by
  have load := rom.load (offset := 548 + 4*op) (n := 4) within
  rw [← Nat.add_assoc] at load
  exact ⟨load.1, load.2.trans word, small⟩

def jump (alu : Alu) (w : Registers) (dest : Nat) :=
  let scaled := alu.left (w 19) 2
  let t := put (put w 12 scaled) 14 0x1a000
  let base := alu.plus 0x1a000 (2^64-1356)
  let t := put (put t 14 base) 12 (alu.plus base scaled)
  put t 12 (alu.signed 32 dest)

structure Dispatch (code : List Insn) (bytes : List Nat) (addr start : Nat) : Prop where
  bank : ∀ alu w, runSegment code alu 3 (start+15) w =
    .read 8 (alu.plus (w 10) 344) fun d =>
    .read 4 (alu.plus d 1540) fun n =>
      let t := put (put w 8 d) 12 (alu.signed 32 n)
      if t 11 ≥ t 12 then .tail (address (start+71)) t else .tail (address (start+18)) t
  valid : ∀ alu w, runSegment code alu 2 (start+18) w =
    let t := put w 12 (alu.plus 0 7)
    if t 12 < t 19 then .tail (address (start+71)) t else .tail (address (start+20)) t
  select : ∀ alu w, runSegment code alu 6 (start+20) w =
    .read 4 (alu.plus (alu.plus (alu.plus 0x1a000 (2^64-1356)) (alu.left (w 19) 2)) 0) fun dest =>
      let t := jump alu w dest
      dispatch code.length (jalrTarget (t 12) 0) t (runSegment code alu 0)
  target : ∀ {domain m}, Link.Rodata domain addr bytes m → ∀ i : Fin 8, Target domain m start i.val

structure Selected (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) (id op : Nat) : Prop
    extends Frame domain v w pc m where
  machine : w 10 = v 10
  reader : w 18 = v 11
  dst : w 13 = v 13
  bank : w 11 = id
  index : w 19 = op

structure Active (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) (id op pool : Nat) : Prop
    extends Selected domain v w pc m id op where
  deques : w 8 = pool

private theorem Dispatch.enter (code : Dispatch (loadLinked text 0) bytes addr start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+20) w m)
    (valid : op < 8) (index : w 19 = op) (target : Target domain m start op) :
    Link.AtPC text domain s (fuel+6) (start+arm op) (jump rv w (address (start+arm op))) m := by
  have place : rv.plus (rv.plus (rv.plus 0x1a000 (2^64-1356)) (rv.left op 2)) 0 = slot op :=
    (show ∀ i : Fin 8, rv.plus (rv.plus (rv.plus 0x1a000 (2^64-1356)) (rv.left i.val 2)) 0 =
      slot i.val by decide +kernel) ⟨op,valid⟩
  apply hit.then_segment image (by decide)
  rw [code.select, index, place]
  refine Link.Reaches.load target.mapped target.word ?_
  have go : jump rv w (address (start+arm op)) 12 = address (start+arm op) := if_pos target.small
  dsimp only
  rw [go, target_aligned (by have := target.small; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem Dispatch.run (code : Dispatch (loadLinked text 0) bytes addr start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+15) w m)
    (selected : Selected domain v w pc m id op) (valid : op < 8)
    (rom : Link.Rodata domain addr bytes m)
    (room : v 10+352 ≤ 2^64) (mapped : Mapped domain 8 (v 10+344))
    (ptr : readLE m 8 (v 10+344) = pool) (fits : pool+1592 ≤ 2^64)
    (table : Mapped domain 1592 pool) (size : readLE m 4 (pool+1540) = count)
    (bound : count ≤ 64) :
    if id < count then ∃ t, Active domain v t pc m id op pool ∧
      Link.AtPC text domain s (fuel+3+2+6) (start+arm op) t m
    else PolicyOp.Answer text domain s v pc m false := by
  let r := put (put w 8 pool) 12 (rv.signed 32 count)
  have check : Link.AtPC text domain s (fuel+3) (if count ≤ id then start+71 else start+18) r m := by
    apply hit.then_segment image (by decide)
    rw [code.bank, selected.machine, show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped ptr ?_
    rw [show rv.plus pool 1540 = pool+1540 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => table i (by omega) (by omega)) size ?_
    have test : r 11 ≥ r 12 ↔ count ≤ id := by
      rw [show r 11 = id from selected.bank, show r 12 = count from if_pos (show count < 2^31 by omega)]
    change Link.Reaches _ (if r 11 ≥ r 12 then _ else _) _ _
    simp only [test]
    split <;> exact Link.Reaches.tail _ _ _ _
  have frame : Frame domain v r pc m :=
    (selected.toFrame.put 8 pool (by decide)).put 12 _ (by decide)
  split
  · rename_i inside
    rw [if_neg (Nat.not_le_of_lt inside)] at check
    let t := put r 12 (rv.plus 0 7)
    have pass : ¬ t 12 < t 19 := by
      rw [show t 12 = 7 from rfl, show t 19 = op from selected.index]
      omega
    have branch := code.valid rv r
    dsimp only at branch
    rw [if_neg pass] at branch
    have go := code.enter image (check.then_tail image (by decide) branch)
      valid selected.index (code.target rom ⟨op,valid⟩)
    have kept (dest : Nat) : Active domain v (jump rv t dest) pc m id op pool := by
      refine ⟨⟨?_, selected.machine, selected.reader, selected.dst, selected.bank, selected.index⟩, rfl⟩
      unfold jump t
      iterate 6 refine Frame.put ?_ _ _ (by decide)
      exact frame
    exact ⟨_, kept _, go⟩
  rename_i outside
  rw [if_pos (Nat.le_of_not_lt outside)] at check
  exact frame.abort layout image check

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
