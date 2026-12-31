import BatchPaymentWrite
import BatchWriteRoute
import CellWriteFrame

/-! Derive the write_cell ABI from the linked visitor. The nested
  call needs a further 48 mapped bytes immediately below rs_batch_visit. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}
variable {cell : Nat}

theorem AtWrite.cellEntry
    (arg : AtWrite text domain s l writePC v pc d index ptr p n m w)
    (code : RegisterPath (loadLinked text 0) writePC cell) (image : Link.Image text)
    (reg : index < 15) (small : n ≤ 520) :
    ∃ t, AtWrite text domain s l cell v pc d index ptr p n m t := by
  obtain ⟨_, hit⟩ := arg.hit
  obtain ⟨t, kept, same, done⟩ := code.enter image hit (arg.register ▸ reg) (arg.length ▸ small)
  refine ⟨t, ⟨_, done⟩, arg.active.move (fun i h _ => kept i h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [same _ (by decide) (by decide)]
  exact arg.link
  exact arg.machine
  exact arg.register
  exact arg.pointer
  exact arg.length
  exact arg.next
  exact arg.descriptor

theorem AtWrite.stack
    (arg : AtWrite text domain s l cell v pc d index ptr p n m w)
    (fits : ∀ i, v i < 2^64) (room : 224 ≤ v 2)
    (mapped : Mapped domain 48 (v 2-224)) :
    CellWrite.Stack domain w (l.start+95) := by
  have top := arg.active.frame.top
  have sp : CellWrite.base w = v 2-224 := by unfold CellWrite.base; omega
  refine ⟨?_, arg.link, by omega, by rw [sp]; exact mapped⟩
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, _, ready, _⟩ := arg.hit
    obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  have quiet : volatile i = false := by simp [volatile]; omega
  have outside : i ∉ slots.map Prod.fst := by simp [slots]; omega
  rw [arg.active.frame.fixed i quiet (by omega) outside]
  exact fits i

theorem AtWrite.enter
    (arg : AtWrite text domain s l writePC v pc d index ptr p n m w)
    (path : RegisterPath (loadLinked text 0) writePC cell)
    (code : CellWrite.Layout (loadLinked text 0) cell) (image : Link.Image text)
    (reg : index < 15) (small : n ≤ 520) (fits : ∀ i, v i < 2^64) (room : 224 ≤ v 2)
    (mapped : Mapped domain 48 (v 2-224)) :
    ∃ t fuel, AtWrite text domain s l cell v pc d index ptr p n m t ∧
      CellWrite.Frame domain t (put t 2 (CellWrite.base t)) (l.start+95) (CellWrite.saved t m) ∧
      Link.AtPC text domain s fuel (cell+7) (put t 2 (CellWrite.base t)) (CellWrite.saved t m) := by
  obtain ⟨t, call⟩ := arg.cellEntry path image reg small
  obtain ⟨_, hit⟩ := call.hit
  have stack := call.stack fits room mapped
  exact ⟨t, _, call, stack.frame, code.enter image hit stack⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
