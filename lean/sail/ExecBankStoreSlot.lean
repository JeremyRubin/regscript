import ExecBankStoreWidth

/-! Normalize the physical destination before any length or payload
  write. The ring arithmetic is shared with rs_source. -/
namespace RegScript.RV64.SailProof.BankStore

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open PushOp

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM} {v w t : Registers}
  {start fuel pc pool row ptr len n first count arena lengths fwd i dest : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8}

def metadata (op : Alu) (w : Registers) (arena offset first capacity stride : Nat) :=
  let t := put (put w 10 arena) 17 offset
  let t := put (put t 5 (op.signed 32 first)) 6 (op.signed 32 capacity)
  put t 7 (op.signed 32 stride)

def ring (op : Alu) (w : Registers) :=
  let t := put w 10 (op.plus (w 10) (w 17))
  let t := put t 11 (op.addWord (w 5) (w 12))
  let t := put t 12 (op.ltU (t 11) (w 6))
  let t := put t 12 (op.plus (t 12) (2^64-1))
  let t := put t 12 (op.mask (t 12) (w 6))
  put t 11 (op.subWord (t 11) (t 12))

def locate (op : Alu) (w : Registers) :=
  let t := put w 12 (op.mul (w 11) (w 7))
  let t := put t 12 (op.left (t 12) 32)
  let t := put t 12 (op.right (t 12) 32)
  put t 10 (op.plus (w 10) (t 12))

structure SlotCode (code : List Insn) (start : Nat) : Prop where
  fields : ∀ op w, runSegment code op 5 (start+20) w =
    .read 8 (op.plus (w 10) 1584) fun arena =>
    .read 4 (op.plus (w 11) 0) fun offset =>
    .read 4 (op.plus (w 11) 8) fun first =>
    .read 4 (op.plus (w 11) 4) fun capacity =>
    .read 4 (op.plus (w 11) 20) fun stride =>
      .tail (address (start+25)) (metadata op w arena offset first capacity stride)
  wrap : ∀ op w, runSegment code op 6 (start+25) w = .tail (address (start+31)) (ring op w)
  slot : ∀ op w, runSegment code op 5 (start+31) w =
    let t := locate op w
    if t 15 = 0 then .tail (address (start+41)) t else .tail (address (start+36)) t

structure Located (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (ptr len lengths index dest : Nat) (b : ReleaseDirectory.Bank) : Prop
    extends Frame domain v w pc m where
  ok : w 8 = 0
  slot : w 10 = dest
  indexEq : w 11 = index
  data : w 13 = ptr
  size : w 14 = len
  table : w 15 = lengths
  fixedEq : w 16 = fixedWidth lengths b

private theorem ringIndex (fields : Checked domain v w pc m pool row fwd ptr len lengths b)
    (data : SourceOp.Row domain m row arena b first count) (space : fwd < b.capacity) :
    ring rv (metadata rv w arena b.offset first b.capacity b.stride) 11 =
      Deque.index first fwd b.capacity := by
  have add : rv.addWord (rv.signed 32 first) fwd = rv.addWord fwd (rv.signed 32 first) := by
    simp only [rv, addw, Nat.add_comm fwd]
  simp [ring, metadata, put, fields.args.logical, add]
  exact SourceOp.wrapped.index data.cursor (Nat.le_of_lt space) data.small

private theorem keptRegs (op : Alu) (w : Registers) (b : ReleaseDirectory.Bank) (arena first : Nat) :
    let t := metadata op w arena b.offset first b.capacity b.stride
    let u := ring op t
    Preserved w (locate op u) ∧ locate op u 8 = w 8 ∧ locate op u 11 = u 11 ∧
      locate op u 13 = w 13 ∧ locate op u 14 = w 14 ∧ locate op u 15 = w 15 ∧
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

theorem Checked.located (fields : Checked domain v w pc m pool row fwd ptr len lengths b)
    (data : SourceOp.Row domain m row arena b first count) (space : fwd < b.capacity) :
    let i := Deque.index first fwd b.capacity
    let t := metadata rv w arena b.offset first b.capacity b.stride
    Located domain v (locate rv (ring rv t)) pc m ptr len lengths i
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
  exact ⟨fields.keep kept (fun _ _ _ => rfl), bank.trans fields.ok,
    stage.trans (Nat.mod_eq_of_lt dest), indexEq.trans i, ptrEq.trans fields.args.data,
    size.trans fields.args.size, table.trans fields.table, mode.trans fields.fixedEq⟩

theorem SlotCode.find (code : SlotCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+20) w m)
    (fields : Checked domain v w pc m pool row fwd ptr len lengths b)
    (memory : Pool domain m pool n) (addressEq : readLE m 8 (pool+1584) = arena)
    (data : SourceOp.Row domain m row arena b first count) (space : fwd < b.capacity) :
    let i := Deque.index first fwd b.capacity
    ∃ t, Located domain v t pc m ptr len lengths i (SourceOp.slotPtr arena b i) b ∧
      Link.AtPC text domain s (fuel+16) (if lengths = 0 then start+41 else start+36) t m := by
  let t := metadata rv w arena b.offset first b.capacity b.stride
  have := memory.room
  have := data.room
  have loaded : Link.AtPC text domain s (fuel+5) (start+25) t m := by
    apply hit.then_segment image (by decide)
    rw [code.fields, fields.args.poolPtr, fields.args.bankPtr,
      show rv.plus pool 1584 = pool+1584 from Nat.mod_eq_of_lt (by omega),
      show rv.plus row 0 = row from Nat.mod_eq_of_lt (by omega),
      show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus row 4 = row+4 from Nat.mod_eq_of_lt (by omega),
      show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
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

end RegScript.RV64.SailProof.BankStore
