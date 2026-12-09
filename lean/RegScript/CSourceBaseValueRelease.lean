import RegScript.CSourceOperand
import RegScript.NativeSegments

namespace RegScript.CSource.CellRelease
open CellWrite Native

private def releaseLines (reg : String) :=
  "static void release_cell(Machine *m, uint16_t id) {\n    m->w->length[" ++ reg ++
  " + id] = m->free_head;\n    m->free_head = id;\n}"

private def body : {s : String // (cMemoryFunction! "release_cell") = releaseLines s ∧ s = "RS_REGISTERS"} :=
  ⟨"RS_REGISTERS", by decide +kernel⟩

private def registers : Nat := if body.val = "RS_REGISTERS" then cEnumValue! "RS_REGISTERS" else 0

/-- A release stores the previous free head in the physical length word.
The span captured by read_cell continues to refer to its original bytes. -/
def call (q : Dest.State σ) (id : UInt16) : Dest.State σ :=
  {q with memory := q.memory.setLength (registers + id.toNat) q.freeHead.toNat, freeHead := id}

theorem bytes_eq (q : Dest.State σ) (id : UInt16) (span : Operand.Borrow) :
    span.bytes (call q id).memory = span.bytes q.memory := by
  cases span <;> rfl

theorem resident {q : Dest.State σ} {l : Layout} (res : Dest.Resident l q.memory) (id : UInt16) :
    Dest.Resident l (call q id).memory := ⟨res.width, res.slots, res.backing⟩

theorem pool_eq (d : Decoder σ) (l : Layout) (q : Dest.State σ) (id : UInt16) :
    (Dest.observe d l (call q id)).cells = (Dest.observe d l q).cells.release id.toNat := by
  apply congrArg (fun len => Native.Cells.mk q.used.toNat id.toNat len)
  funext j
  change ((if 15 + j = 15 + id.toNat then _ else _ : UInt16)).toNat = _
  by_cases h : j = id.toNat <;> simp [h, Cells.setLength, Dest.observe]

theorem slot_away (d : Decoder σ) (l : Layout) (q : Dest.State σ) (id : UInt16)
    (j : Nat) (other : j ≠ 15 + id.toNat) :
    slotValue d l (call q id).memory j = slotValue d l q.memory j := by
  simp [slotValue, call, Memory.setLength, show registers = 15 from rfl, other]

theorem regs_eq (d : Decoder σ) (l : Layout) (q : Dest.State σ) (id : UInt16) :
    (Dest.observe d l (call q id)).registers = (Dest.observe d l q).registers := by
  funext r
  apply slot_away
  have := r.isLt
  omega

theorem value_away (d : Decoder σ) (l : Layout) (q : Dest.State σ) (id : UInt16)
    (j : Nat) (other : j ≠ id.toNat) :
    (Dest.observe d l (call q id)).value j = (Dest.observe d l q).value j := by
  unfold Dest.observe
  simp only
  split
  · exact slot_away _ _ _ _ _ (by omega)
  · rfl

end RegScript.CSource.CellRelease
