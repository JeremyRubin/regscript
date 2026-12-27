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
  machine : v 10+352 ≤ 2^64
  mapped : Mapped domain 8 (v 10+344)
  pointer : readLE m 8 (v 10+344) = pool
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

def bitRegs (op : Alu) (w : Registers) (pool flags : Nat) :=
  let t := put (put w 14 pool) 13 flags
  let t := put t 13 (op.shift flags (w 11))
  put (put t 15 (op.mask (t 13) 1)) 13 (op.plus (w 12) 0)

structure ReadCellCode (code : List Insn) (entry : Nat) : Prop where
  select : ∀ op w, runSegment code op 6 entry w =
    .read 8 (op.plus (w 10) 344) fun pool =>
      .read 2 (op.plus pool 1874) fun flags =>
        let t := bitRegs op w pool flags
        if t 15 = 0 then .tail (address (entry+20)) t else .tail (address (entry+6)) t
  shadow : ∀ op w, runSegment code op 14 (entry+6) w =
    .read 8 (op.plus (w 14) 1864) fun shadow =>
      let t := shadowIndex op 10 11 12 w shadow
      .read 2 (op.plus (t 11) 0) fun len =>
        let u := shadowValue op 10 12 11 t len
        (.write 8 (op.plus (u 13) 0) (u 10) <|
         .write 8 (op.plus (u 13) 8) (u 11) <|
           dispatch code.length (jalrTarget (u 1) 0) (put u 10 (op.plus 0 1)) (runSegment code op 0))
  cell : ∀ op w, runSegment code op 14 (entry+20) w =
    LoadSite.replace.read op w (entry+37) (entry+34)
  publish : ∀ op w, runSegment code op 4 (entry+37) w =
    (.write 8 (op.plus (w 13) 0) (w 11) <|
    .write 8 (op.plus (w 13) 8) (w 12) <|
      dispatch code.length (jalrTarget (w 1) 0) (put w 10 (op.plus 0 1)) (runSegment code op 0))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
