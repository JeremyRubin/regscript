import Link.Rodata
import WalkRegisterState
import WalkExecStackBounds
import RegScript.ChargePrograms

/-! Caller memory, machine and workspace shared by the public entry,
  deque scan and execution. The additional stack bounds cover the
  deepest nested writer below the frame used by the scan. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

open CSource.Charge

variable {domain : Nat → Prop} {v : Registers} {m a : RAM}
  {workspace slots width length pos : Nat}

def dequeView (caller : Registers) :=
  let bottom := caller 2-22576
  put (put caller 2 bottom) 12 (bottom+10560)

/-- The resident entry reads the optional tracker from the verifier
    table after the directory scan and bank allocation. -/
def trackerSlot (m : RAM) (machine : Nat) := readLE m 8 (machine+8) + 72

structure ResidentPages (domain : Nat → Prop) (v : Registers) (workspace : Nat) (m : RAM) : Prop where
  room : trackerSlot m (v 10)+8 ≤ 2^64
  mapped : Mapped domain 8 (trackerSlot m (v 10))
  disabled : readLE m 8 (trackerSlot m (v 10)) = 0
  safe : OutsideDeque v (trackerSlot m (v 10)) 8
  clear : trackerSlot m (v 10)+8 ≤ workspace ∨ workspace+1066 ≤ trackerSlot m (v 10)

theorem ResidentPages.keep (pages : ResidentPages domain v workspace m)
    (pointer : ∀ k, v 10+8 ≤ k → k < v 10+16 → a k = m k)
    (tracker : ∀ k, trackerSlot m (v 10) ≤ k → k < trackerSlot m (v 10)+8 → a k = m k) :
    ResidentPages domain v workspace a := by
  have same : trackerSlot a (v 10) = trackerSlot m (v 10) := by
    unfold trackerSlot
    rw [read_same _ _ pointer]
  constructor <;> rw [same]
  · exact pages.room
  · exact pages.mapped
  · exact (read_same _ _ tracker).trans pages.disabled
  · exact pages.safe
  · exact pages.clear

structure DequeInput (domain : Nat → Prop) (v caller : Registers) (pc : Nat) (m : RAM)
    (program : List UInt8) (addr : Nat) (bytes : List Nat) (work : Work) (workspace : Nat)
    : Prop extends DequeCaller domain v caller pc where
  pages : ResidentPages domain v workspace m
  length : caller 12 = program.length
  short : program.length < 2^32
  nonnull : caller 11 ≠ 0
  endPtr : caller 11+program.length < 2^64
  wire : Mapped domain program.length (caller 11)
  byte : ∀ i b, program[i]? = some b → readLE m 1 (caller 11 + i) = b.toNat
  wireSafe : OutsideDeque v (caller 11) program.length
  rom : Link.Rodata domain addr bytes m
  covers : addr ≤ 0x1b4f0 ∧ 0x1b714 ≤ addr+bytes.length
  constants : OutsideDeque v addr bytes.length
  pointer : readLE m 8 (caller 10) = workspace
  space : workspace+1066 < 2^64
  spent : readLE m 4 (caller 10+16) = work.spent.toNat
  balance : readLE m 4 (caller 10+20) = work.remaining.toNat

structure ArenaHeader (m : RAM) (workspace slots width : Nat) : Prop where
  resident : readLE m 4 (workspace+3072) = 15+slots
  cell : readLE m 4 (workspace+3076) = width

theorem ArenaSpace.headerSize (_space : ArenaSpace domain v workspace slots width) :
    3080 ≤ workspaceSize slots width := by unfold workspaceSize; omega

theorem ArenaSpace.fits (space : ArenaSpace domain v workspace slots width) :
    workspace+3080 ≤ 2^64 := Nat.le_trans (Nat.add_le_add_left space.headerSize _) space.room

theorem ArenaHeader.keep
    (data : ArenaHeader m workspace slots width)
    (same : ∀ k, workspace+3072 ≤ k → k < workspace+3080 → a k = m k) :
    ArenaHeader a workspace slots width :=
  ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.resident,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.cell⟩

def AwayFromWorkspace (workspace slots width p n : Nat) :=
  p+n ≤ workspace ∨ workspace+workspaceSize slots width ≤ p

structure WorkspaceSeparation (workspace slots width p n addr size : Nat) : Prop where
  wire : AwayFromWorkspace workspace slots width p n
  rom : AwayFromWorkspace workspace slots width addr size

structure MoveSpace (domain : Nat → Prop) (v : Registers)
    (origin size romSize workspace width : Nat) : Prop where
  room : execStackDepth ≤ v 2
  mapped : Mapped domain (execStackDepth-4000) (v 2-execStackDepth)
  wire : origin+size ≤ v 2-execStackDepth ∨ v 2+22576 ≤ origin
  rom : 0x1b4f0+romSize ≤ v 2-execStackDepth ∨ v 2+22576 ≤ 0x1b4f0 ∧ v 10+352 ≤ 0x1b4f0
  cells : workspace+(3080+15*width) ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace

structure StreamCounters (v : Registers) (m : RAM) (length pos : Nat) : Prop where
  size : readLE m 8 (v 10+48) = length
  position : readLE m 8 (v 10+56) = pos

theorem StreamCounters.keep (data : StreamCounters v m length pos)
    (same : ∀ k, v 10+48 ≤ k → k < v 10+64 → a k = m k) :
    StreamCounters v a length pos :=
  ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.size,
    (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans data.position⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
