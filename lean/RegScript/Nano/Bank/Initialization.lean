import RegScript.Nano.Bank.Arena
import RegScript.ReleaseInterpreter

namespace RegScript.NanoBase.BankArena
open Compile BankProgram

private def flag : Fin (bits 520) := ⟨0,by decide⟩

/-- Allocating a bank only needs to clear its occupancy bits. All stale
length and payload pins may retain arbitrary previous contents. -/
def clearLive (rs : List (Fin r)) : Body (r * bits 520) :=
  rs.foldr (fun x code => .seq (.literal (wire x flag) false) code) .skip

theorem clearLive_eq (rs : List (Fin r)) (f : Frame (r * bits 520)) :
    ∃ g, run (clearLive rs) f = some g ∧ ∀ row pin,
      view g row pin = if row ∈ rs ∧ pin = flag then false else view f row pin := by
  induction rs generalizing f with
  | nil => exact ⟨f,rfl,by simp⟩
  | cons x xs ih =>
    let mid : Frame (r * bits 520) := fun j => if j = wire x flag then false else f j
    obtain ⟨g,ok,mask⟩ := ih mid
    refine ⟨g, ?_, ?_⟩
    · exact ok
    · intro row pin
      rw [mask]
      by_cases cell : row = x <;> by_cases inTail : row ∈ xs <;> by_cases selected : pin = flag <;>
        simp_all [view, mid, wire_inj]

def freshFrom (cells : Nat) (shape : BankStorage.Shape) (dirty : Frame (width cells)) :=
  let frame := writeRow dirty (inp cells) (header shape)
  (run (clearLive (slots cells)) frame).map (decode cells)

theorem freshFrom_eq (cells : Nat) (shape : BankStorage.Shape) (dirty : Frame (width cells))
    (widthOk : shape.width < 2^64) (capOk : shape.capacity < 2^64) :
    freshFrom cells shape dirty = some (⟨shape, []⟩ : Record) := by
  let record : Record := ⟨shape, []⟩
  let f := writeRow dirty (inp cells) (header shape)
  obtain ⟨g, ok, mask⟩ := clearLive_eq (slots cells) f
  change ((run (clearLive (slots cells)) f).map (decode cells)) = _
  rw [ok]
  change some (decode cells g) = some record
  apply congrArg some
  have inpNot := (List.nodup_cons.mp (inputDistinct cells)).1
  have keptHeader : view g (inp cells) = view (encode cells record) (inp cells) := by
    have headerDirty : view f (inp cells) = header shape := read_write (w := bits 520) dirty _ _ _ |>.trans (if_pos rfl)
    funext j; simp [mask, encode, record, inpNot, read_write, headerDirty]
  have empty : observe g = [] := by
    have noLive : ((slots cells).map (view g)).takeWhile occupied = [] := by
      cases h : slots cells with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons]
        apply List.takeWhile_cons_of_neg
        change ¬view g x flag = true
        rw [mask]; simp [h]
    simp [observe, observeRows, noLive]
  have dec := decode_encode cells record (by simp [record]) (by simp [valid, record, widthOk, capOk])
  apply Eq.trans _ dec
  have cellsEq : observe (encode cells record) = [] := by
    exact congrArg ReleaseMachine.Bank.values dec
  simp [decode, keptHeader, empty, cellsEq]

private def declaredShape (b : ReleaseDirectory.Bank) : BankStorage.Shape :=
  ⟨b.width, b.capacity, Arithmetic.lt b.width b.stride || Arithmetic.lt b.stride b.width⟩

private theorem declaredShape_eq (b : ReleaseDirectory.Bank) :
    declaredShape b = (ReleaseInterpreter.freshBank b).shape := by
  rcases Nat.lt_trichotomy b.width b.stride with lt | eq | gt
  · simp [declaredShape, ReleaseInterpreter.freshBank, ReleaseDirectory.Bank.variable, lt, Nat.ne_of_lt lt]
  · simp [declaredShape, ReleaseInterpreter.freshBank, ReleaseDirectory.Bank.variable, eq]
  · simp [declaredShape, ReleaseInterpreter.freshBank, ReleaseDirectory.Bank.variable, gt, Nat.ne_of_gt gt]

def fresh (b : ReleaseDirectory.Bank) : Record :=
  let v : Record := ⟨declaredShape b, b.initialValues⟩
  if b.array then
    if b.width≤520 ∧ b.capacity<2^64 then decode b.capacity (encode b.capacity v) else v
  else if b.width < 2^64 ∧ b.capacity < 2^64 then
    (freshFrom b.capacity (declaredShape b) (fun _ => false)).getD v
  else v

@[csimp] theorem fresh_eq : fresh = ReleaseInterpreter.freshBank := by
  funext b
  rw [fresh,declaredShape_eq]
  cases filled : b.array
  · simp only [Bool.false_eq_true,if_false]
    split
    · rename_i h
      rw [freshFrom_eq _ _ _ h.1 h.2,Option.getD_some]
      simp [ReleaseInterpreter.freshBank,ReleaseDirectory.Bank.initialValues,ReleaseDirectory.Bank.count,filled]
    · rfl
  · simp only [if_true]
    split
    · rename_i h
      apply decode_encode
      · simp [ReleaseDirectory.Bank.initialValues,ReleaseDirectory.Bank.count,filled]
      · simp only [valid,ReleaseInterpreter.freshBank,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
        refine ⟨⟨decide_eq_true (by omega : b.width<2^64),decide_eq_true h.2⟩,?_⟩
        intro x mem
        have eq : x=b.zeroValue := (List.mem_replicate.mp mem).2
        rw [eq,ReleaseDirectory.Bank.zeroValue]
        split <;> simp_all
    · rfl

end RegScript.NanoBase.BankArena
