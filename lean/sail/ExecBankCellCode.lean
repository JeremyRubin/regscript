import ExecBankResidentCode

/-! The out-of-line read_cell call used by BWRITE reads an ordinary
  register. Its dirty bit selects the live slot. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}

structure EditSource (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pool workspace width reg len : Nat) : Prop where
  index : reg < 15
  dst : v 13 = reg
  machine : v 10+360 ≤ 2^64
  mapped : Mapped domain 8 (v 10+352)
  pointer : readLE m 8 (v 10+352) = pool
  nonzero : pool ≠ 0
  room : pool+1876 ≤ 2^64
  flags : Mapped domain 2 (pool+1874)
  data : SourceOp.Workspace domain m (v 10) workspace width
  slot : Slot domain m pool workspace width reg len

theorem EditSource.mask (data : EditSource domain v m pool workspace width reg len) :
    rv.mask (rv.shift (readLE m 2 (pool+1874)) reg) 1 = (dirty m pool reg).toNat :=
  dirtyMask m pool (Nat.mod_eq_of_lt (by have := data.index; omega))

theorem EditSource.bounds (data : EditSource domain v m pool workspace width reg len) :
    selected m pool workspace width reg < 2^64 ∧ len ≤ 520 := by
  have := data.index
  have slot := data.slot
  unfold Slot at slot
  unfold selected
  split at slot
  · rename_i flag
    have := slot.room
    rw [if_pos flag]
    unfold CellWrite.payload
    exact ⟨by omega, slot.fits⟩
  rename_i flag
  have := data.data.space
  have := data.data.bound
  have := data.data.positive
  have := CellWrite.residentBound (width := width) data.index
  rw [if_neg flag]
  unfold CellWrite.residentPtr
  omega

def flagRegs (op : Alu) (w : Registers) (i j flags : Nat) :=
  let t := put w i flags
  let t := put t i (op.shift (t i) (t j))
  put t i (op.mask (t i) 1)

def readBase (op : Alu) (w : Registers) (ws : Nat) :=
  put (put (put w 15 ws) 14 (op.plus 0 15)) 12 (op.plus ws 2047)

def readData (op : Alu) (w : Registers) (width : Nat) :=
  let t := put w 16 (op.signed 32 width)
  let t := put t 12 (op.mul (t 16) (t 11))
  let t := put t 12 (op.left (t 12) 32)
  let t := put t 12 (op.right (t 12) 32)
  let t := put t 12 (op.plus (t 15) (t 12))
  let t := put t 12 (op.plus (t 12) 2047)
  put t 14 (op.plus (t 12) 2033)

def readIndex (op : Alu) (w : Registers) :=
  let t := put w 11 (op.left (w 11) 32)
  let t := put t 11 (op.right (t 11) 31)
  put t 11 (op.plus (t 15) (t 11))

structure ReadCellCode (code : List Insn) (entry : Nat) : Prop where
  select : ∀ op w, runSegment code op 3 entry w =
    .read 8 (op.plus (w 10) 352) fun pool =>
      let t := put (put w 13 (op.plus (w 12) 0)) 12 pool
      if t 12 = 0 then .tail (address (entry+21)) t else .tail (address (entry+3)) t
  dirty : ∀ op w, runSegment code op 4 (entry+3) w =
    .read 2 (op.plus (w 12) 1874) fun flags =>
      let t := flagRegs op w 14 11 flags
      if t 14 = 0 then .tail (address (entry+21)) t else .tail (address (entry+7)) t
  shadow : ∀ op w, runSegment code op 14 (entry+7) w =
    .read 8 (op.plus (w 12) 1864) fun shadow =>
      let t := shadowIndex op 10 11 12 w shadow
      .read 2 (op.plus (t 11) 0) fun len =>
        let u := shadowValue op 10 12 11 t len
        (.write 8 (op.plus (u 13) 0) (u 10) <|
         .write 8 (op.plus (u 13) 8) (u 11) <|
           dispatch code.length (jalrTarget (u 1) 0) (put u 10 (op.plus 0 1)) (runSegment code op 0))
  cell : ∀ op w, runSegment code op 4 (entry+21) w =
    .read 8 (op.plus (w 10) 0) fun ws =>
      let t := readBase op w ws
      if t 11 < t 14 then .tail (address (entry+27)) t else .tail (address (entry+25)) t
  value : ∀ op w, runSegment code op 8 (entry+27) w =
    .read 4 (op.plus (w 12) 2009) fun width =>
      .tail (address (entry+42)) (readData op w width)
  length : ∀ op w, runSegment code op 5 (entry+42) w =
    let t := readIndex op w
    .read 2 (op.plus (t 11) 2016) fun len =>
      let u := put t 12 len
      if u 16 ≥ u 12 then .tail (address (entry+51)) u else .tail (address (entry+47)) u
  publish : ∀ op w, runSegment code op 4 (entry+51) w =
    (.write 8 (op.plus (w 13) 0) (w 14) <|
    .write 8 (op.plus (w 13) 8) (w 12) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
