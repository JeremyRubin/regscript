import PushWidth

/-! Locate the next unused slot. The compiled producer wraps the
  sum of first and count using the same mask as the bank reader. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool ptr len n first count arena lengths : Nat}
  {b : ReleaseDirectory.Bank}

def metadata (op : Alu) (w : Registers) (arena offset first capacity stride : Nat) :=
  let t := put (put w 10 arena) 11 offset
  let t := put (put t 17 (op.signed 32 first)) 5 (op.signed 32 capacity)
  put t 6 (op.signed 32 stride)

def ring (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 10) (w 11))
  let t := put t 11 (op.addWord (w 17) (w 15))
  let t := put t 15 (op.ltU (t 11) (w 5))
  let t := put t 15 (op.plus (t 15) (2^64-1))
  let t := put t 15 (op.mask (t 15) (w 5))
  put t 11 (op.subWord (t 11) (t 15))

def locate (op : Alu) (w : Registers) :=
  let t := put w 15 (op.mul (w 11) (w 6))
  let t := put t 15 (op.left (t 15) 32)
  let t := put t 15 (op.right (t 15) 32)
  put t 10 (op.plus (w 10) (t 15))

structure SlotCode (code : List Insn) (push : Nat) : Prop where
  fields : ∀ op w, runSegment code op 5 (push+34) w =
    .read 8 (op.plus (w 10) 1584) fun arena =>
    .read 4 (op.plus (w 8) 0) fun offset =>
    .read 4 (op.plus (w 8) 8) fun first =>
    .read 4 (op.plus (w 8) 4) fun capacity =>
    .read 4 (op.plus (w 8) 20) fun stride =>
      .tail (address (push+39)) (metadata op w arena offset first capacity stride)
  wrap : ∀ op w, runSegment code op 6 (push+39) w = .tail (address (push+45)) (ring op w)
  slot : ∀ op w, runSegment code op 5 (push+45) w =
    let t := locate op w
    if t 14 = 0 then .tail (address (push+55)) t else .tail (address (push+50)) t

structure Located (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool ptr len lengths index dest : Nat) (b : ReleaseDirectory.Bank) : Prop
    extends Frame domain v w pc m where
  bankPtr : w 8 = pool
  slot : w 10 = dest
  indexEq : w 11 = index
  data : w 12 = ptr
  size : w 13 = len
  table : w 14 = lengths
  fixedEq : w 16 = fixedWidth lengths b

private theorem ringIndex (fields : Checked domain v w pc m pool ptr len count lengths b)
    (data : SourceOp.Row domain m pool arena b first count) (space : count < b.capacity) :
    ring rv (metadata rv w arena b.offset first b.capacity b.stride) 11 =
      Deque.index first count b.capacity := by
  have add : rv.addWord (rv.signed 32 first) count = rv.addWord count (rv.signed 32 first) := by
    simp only [rv, addw, Nat.add_comm count]
  simp [ring, metadata, put, fields.countEq, add]
  exact SourceOp.wrapped.index data.cursor (Nat.le_of_lt space) data.small

private theorem keptRegs (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (arena first : Nat) :
    let t := metadata op w arena b.offset first b.capacity b.stride
    let u := ring op t
    Preserved w (locate op u) ∧ locate op u 8 = w 8 ∧ locate op u 11 = u 11 ∧
      locate op u 12 = w 12 ∧ locate op u 13 = w 13 ∧ locate op u 14 = w 14 ∧
      locate op u 16 = w 16 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold locate ring metadata
  iterate 14 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem slotAddress (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank)
    (arena first : Nat) :
    let t := metadata op w arena b.offset first b.capacity b.stride
    let u := ring op t
    locate op u 10 = op.plus (op.plus arena b.offset)
      (op.right (op.left (op.mul (u 11) (op.signed 32 b.stride)) 32) 32) := rfl

theorem Checked.located (fields : Checked domain v w pc m pool ptr len count lengths b)
    (data : SourceOp.Row domain m pool arena b first count) (space : count < b.capacity) :
    let i := Deque.index first count b.capacity
    let t := metadata rv w arena b.offset first b.capacity b.stride
    Located domain v (locate rv (ring rv t)) pc m pool ptr len lengths i
      (SourceOp.slotPtr arena b i) b := by
  obtain ⟨kept, bank, indexEq, ptrEq, size, table, mode⟩ := keptRegs rv w b arena first
  have i := ringIndex fields data space
  obtain ⟨offset, dest⟩ := data.slot (SourceOp.wrapped.small data.cursor space)
  have := data.limit
  have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity by omega)
  have stage := slotAddress rv w b arena first
  dsimp only at stage
  rw [i, show rv.signed 32 b.stride = b.stride from if_pos (by omega),
    show rv.plus arena b.offset = arena+b.offset from Nat.mod_eq_of_lt data.base,
    SourceOp.slotOffset _ _ offset] at stage
  exact ⟨fields.keep kept (fun _ _ _ => rfl), bank.trans fields.bankPtr,
    stage.trans (Nat.mod_eq_of_lt dest), indexEq.trans i, ptrEq.trans fields.data,
    size.trans fields.size, table.trans fields.table, mode.trans fields.fixedEq⟩

theorem SlotCode.find (code : SlotCode (loadLinked text 0) push)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (push+34) w m)
    (fields : Checked domain v w pc m pool ptr len count lengths b)
    (memory : Pool domain m pool n) (addressEq : readLE m 8 (pool+1584) = arena)
    (data : SourceOp.Row domain m pool arena b first count) (space : count < b.capacity) :
    let i := Deque.index first count b.capacity
    ∃ t, Located domain v t pc m pool ptr len lengths i (SourceOp.slotPtr arena b i) b ∧
      Link.AtPC text domain s (fuel+16) (if lengths = 0 then push+55 else push+50) t m := by
  let t := metadata rv w arena b.offset first b.capacity b.stride
  have := memory.room
  have loaded : Link.AtPC text domain s (fuel+5) (push+39) t m := by
    apply hit.then_segment image (by decide)
    rw [code.fields, fields.poolPtr, fields.bankPtr,
      show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 0 = pool from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 8 = pool+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 4 = pool+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus pool 20 = pool+20 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => memory.mapped k (by omega) (by omega)) addressEq
      (.load (fun k lo hi => data.mapped k lo (by omega)) data.offset
      (.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.start
      (.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.capacity
      (.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.stride
        (.tail _ _ _ _)))))
  let u := ring rv t
  have wrapped := loaded.then_tail image (by decide) (code.wrap rv t)
  have placed := fields.located data space
  refine ⟨_, placed, ?_⟩
  have move := code.slot rv u
  dsimp only at move
  rw [placed.table] at move
  split <;> rename_i test
  · rw [if_pos test] at move
    exact wrapped.then_tail image (by decide) move
  rw [if_neg test] at move
  exact wrapped.then_tail image (by decide) move

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
