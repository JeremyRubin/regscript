import WalkExecInitialLinked
import SourceBorrow

/-! Relate the seven rows in linked read-only memory to the values
  written by the active streaming-state operation. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.InitialState

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier ReleaseMachine

variable {domain : Nat → Prop} {m : RAM} {b id : UInt8} {args rest : Bytes}

theorem shape (selected : Extensions.opcode b (args ++ rest) = some .initial)
    (read : Extensions.Opcode.initial.frame (b.toNat%16) (args ++ rest) = some (.op args rest)) :
    ∃ id : UInt8, args = [255,id] ∧ 16 ≤ id.toNat ∧ id.toNat ≤ 22 ∧
      b.toNat / 16 = 2 ∧ handler b = 87 ∧ Extensions.opcode b [255,id] = some .initial := by
  have len : args.length = 2 := by
    rw [Extensions.Opcode.frame, Wire.CPolicyFrame.fixed_prefix] at read
    split at read
    · injection read with same
      injection same with args_eq _
      rw [← args_eq, List.length_take, Nat.min_eq_left (by assumption)]
    contradiction
  obtain _ | ⟨tag, tail⟩ := args
  · contradiction
  obtain _ | ⟨id, tail⟩ := tail
  · simp at len
  have eq : tail = [] := List.length_eq_zero_iff.mp (Nat.succ.inj (Nat.succ.inj len))
  subst tail
  have chosen : Extensions.opcode b [tag,id] = some .initial := by
    simpa [Extensions.opcode] using selected
  have empty : Extensions.opcode b [] ≠ some .initial :=
    (show ∀ i : Fin 256, Extensions.opcode (UInt8.ofFin i) [] ≠ some .initial by
      decide +kernel) b.toFin
  unfold Extensions.opcode at selected empty
  split at selected
  · rename_i op eq
    rw [eq] at empty
    exact (empty selected).elim
  split at selected
  · split at selected <;> contradiction
  split at selected
  · rename_i family
    simp only [List.cons_append, List.nil_append] at selected
    split at selected
    · rename_i valid
      obtain ⟨rfl, low, high⟩ := valid
      have route : handler b = 87 :=
        (show ∀ i : Fin 256, i.val / 16 = 2 → handler (UInt8.ofFin i) = 87 by
          decide +kernel) b.toFin family
      exact ⟨id, rfl, low, high, family, route, chosen⟩
    contradiction
  contradiction

theorem length (image : List Nat) (row : Nat) : (bytes image row).length = 40 := by
  simp [bytes]

theorem borrow {image : List Nat} (rom : Link.Rodata domain dataAddress image m)
    (limit : 0xc8e + 7 * 40 ≤ image.length)
    (valid : 16 ≤ id.toNat ∧ id.toNat ≤ 22) :
    SourceOp.Borrow domain m (pointer id) (bytes image (id.toNat-16)) := by
  unfold pointer
  refine ⟨by rw [length]; omega, ?_, ?_⟩
  · rw [length]
    intro i lo hi
    apply rom.mapped
    · change 0x1b658 ≤ i; omega
    change i < 0x1b658 + image.length; omega
  intro i x get
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  rw [length] at bound
  rw [bytes, List.getElem?_map, List.getElem?_eq_getElem
    (by rw [List.length_range]; exact bound), List.getElem_range] at get
  cases get
  rw [readLE, readLE, Nat.mul_zero, Nat.add_zero, show
    0x1c2e6 + 40 * (id.toNat - 16) + i =
      dataAddress + (0xc8e + 40 * (id.toNat - 16) + i) by unfold dataAddress; omega,
    rom.bytes _ (by omega)]
  simp only [Link.dataBytes, List.getElem?_drop, Nat.add_assoc]

theorem execute (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ords : List Nat)
    (pos : Nat) (st : State) (selected : Extensions.opcode b [255,id] = some .initial)
    (valid : 16 ≤ id.toNat ∧ id.toNat ≤ 22) :
    (Extensions.services ctx host).ordinary ords pos b [255,id] st = (do
      let (_, u) ← ReleaseMachine.write (b.toNat%16) (bytes rodata (id.toNat-16)) {st with code := []}
      guard u.code.isEmpty
      return u) := by
  have row := exec_initial_rom.2 ⟨id.toNat-16, by omega⟩
  change Extensions.initialStates[id.toNat-16]? = some _ at row
  simp only [Extensions.services, selected, framed, StateT.run, Extensions.Opcode.perform,
    bind, StateT.bind, codeByte, pure, Option.bind_some, row]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.InitialState
