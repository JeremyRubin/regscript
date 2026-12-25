import ExecBankPopLength

/-! Save the borrowed payload pointer before changing the ring metadata.
  The live slots and the payload itself are left untouched. -/
namespace RegScript.RV64.SailProof.BankOp.Pop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start fuel op arena first count row capacity p n : Nat}
  {b : ReleaseDirectory.Bank}

def newHead (op first capacity : Nat) :=
  if op = 4 then Deque.index first 1 capacity else first

def Edited (v : Registers) (row : Nat) (a m : RAM) :=
  ∀ i, (i < base v+16 ∨ base v+24 ≤ i) → (i < row+8 ∨ row+16 ≤ i) → a i = m i

structure Staged (domain : Nat → Prop) (v w : Registers) (pc : Nat) (a : RAM)
    (row count n : Nat) : Prop extends Frame domain v w pc a where
  machine : w 10 = v 10
  dst : w 13 = v 13
  addr : w 11 = row
  left : w 12 = count-1
  len : w 14 = n

def Marked (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (op row first capacity count p n : Nat) :=
  ∃ fuel t a, Staged domain v t pc a row count n ∧ Edited v row a m ∧
    readLE a 8 (base v+16) = p ∧ readLE a 4 (row+8) = newHead op first capacity ∧
    Link.AtPC text domain s fuel (start+215) t a

private theorem advancedHead (alu : Alu) (t : Registers) :
    advanced alu t 15 = ring alu (alu.addWord (t 16) 1) (t 15) := rfl

private theorem Code.bump (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+209) w a)
    (c : Current domain v w pc a 4 row first b.capacity count)
    (data : SourceOp.Row domain m row arena b first count) (above : v 2 ≤ row)
    (len : w 14 = n) (ptr : readLE a 8 (base v+16) = p) (edit : Edited v row a m) :
    Marked text domain s v pc start m 4 row first b.capacity count p n := by
  have := data.room
  have := data.cursor
  have := c.stack.top
  let next := Deque.index first 1 b.capacity
  have val := advancedHead rv w
  rw [c.head, c.cap, ring_eq data.cursor (by omega) data.small] at val
  have fits : next < 2^32 := by
    have := data.small
    have bound : next < b.capacity := Deque.index_lt data.cursor (by omega)
    omega
  have word : rv.low (advanced rv w 15) = next := by
    rw [val]
    exact Nat.mod_eq_of_lt fits
  have staged (alu : Alu) : Staged domain v (advanced alu w) pc a row count n := by
    refine ⟨?_, c.machine, c.dst, c.address, c.left, len⟩
    unfold advanced
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact c.toFrame
  let z := storeLE a 4 (row+8) next
  have keep : Frame domain v (advanced rv w) pc z :=
    (staged rv).toFrame.keep (.refl _) (fun _ _ hi => store_outside _ _ _ _ _ (by omega))
  refine ⟨fuel+6, _, z, ⟨keep, c.machine, c.dst, c.address, c.left, len⟩, ?_,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans ptr, read_store _ 4 _ _ fits, ?_⟩
  · exact fun i stack away => (store_outside _ _ _ _ _ (by omega)).trans (edit i stack away)
  apply hit.then_segment image (by decide)
  rw [code.front, c.address, show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store word (Link.Reaches.tail _ _ _ _)

private theorem Code.mark (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+206) w m)
    (c : Current domain v w pc m op row first b.capacity count)
    (data : SourceOp.Row domain m row arena b first count) (above : v 2 ≤ row)
    (ptr : w 17 = p) (len : w 14 = n) (fits : p < 2^64) :
    Marked text domain s v pc start m op row first b.capacity count p n := by
  have := c.stack.top
  have := c.stack.fits 2
  let a := storeLE m 8 (base v+16) p
  let t := put w 5 (rv.plus 0 4)
  have saved : Current domain v t pc a op row first b.capacity count := by
    have live := c.temp 5 (rv.plus 0 4) (by decide)
    exact ⟨live.toFrame.keep (.refl _) (fun _ lo _ => store_outside _ _ _ _ _ (by omega)),
      live.machine, live.dst, live.mode, live.address, live.left, live.head, live.cap⟩
  have ready : Link.AtPC text domain s (fuel+3) (if op ≠ 4 then start+215 else start+209) t a := by
    apply hit.then_segment image (by decide)
    rw [code.save, ptr, c.mode, c.sp, show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store rfl ?_
    change Link.Reaches _ (if op ≠ 4 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have pointer : readLE a 8 (base v+16) = p := read_store _ _ _ _ fits
  have edit : Edited v row a m := fun _ outside _ => store_outside _ _ _ _ _ outside
  by_cases back : op ≠ 4
  · rw [if_pos back] at ready
    refine ⟨_, _, a, ⟨saved.toFrame, saved.machine, saved.dst, saved.address, saved.left, len⟩,
      edit, pointer, ?_, ready⟩
    rw [newHead, if_neg back]
    exact (read_disjoint _ _ _ _ _ _ (by omega)).trans data.start
  rw [if_neg back] at ready
  have eq : op = 4 := by omega
  subst op
  exact code.bump image ready saved data above len pointer edit

structure Ready (domain : Nat → Prop) (v w : Registers) (pc : Nat) (a : RAM) (p n : Nat) : Prop
    extends Frame domain v w pc a where
  machine : w 10 = v 10
  dst : w 13 = v 13
  len : w 14 = n
  pointer : readLE a 8 (base v+16) = p

theorem Code.commit (code : Code (loadLinked text 0) start)
    (image : Link.Image text) (found : Found text domain s v pc start m op row first b.capacity count p n)
    (data : SourceOp.Row domain m row arena b first count) (above : v 2 ≤ row) (room : p < 2^64) :
    ∃ fuel w a, Ready domain v w pc a p n ∧ Edited v row a m ∧
      readLE a 4 (row+8) = newHead op first b.capacity ∧ readLE a 4 (row+12) = count-1 ∧
      Link.AtPC text domain s fuel (start+216) w a := by
  obtain ⟨_, _, live, ptr, len, hit⟩ := found
  obtain ⟨fuel, t, a, stage, edit, pointer, head, next⟩ := code.mark image hit live data above ptr len room
  have := stage.stack.top
  have := data.room
  have := data.countBound
  have fits : count-1 < 2^32 := by omega
  let z := storeLE a 4 (row+12) (count-1)
  have keep : Frame domain v t pc z :=
    stage.toFrame.keep (.refl _) (fun _ _ hi => store_outside _ _ _ _ _ (by omega))
  refine ⟨fuel+1, t, z, ⟨keep, stage.machine, stage.dst, stage.len,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans pointer⟩, ?_,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans head, read_store _ 4 _ _ fits, ?_⟩
  · exact fun i stack away => (store_outside _ _ _ _ _ (by omega)).trans (edit i stack away)
  apply next.then_segment image (by decide)
  rw [code.count, stage.addr, stage.left, show rv.plus row 12 = row+12 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store (Nat.mod_eq_of_lt fits) (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Pop
