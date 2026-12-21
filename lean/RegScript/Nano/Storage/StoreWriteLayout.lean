import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Storage.StoreEmbedding
import RegScript.Nano.Storage.WriteSequence

namespace RegScript.NanoBase.OperandFrame.StoreFrame

/-- The arithmetic result row may live anywhere outside the stored
machine. All register, stack, and count separation then follows from
the concrete layout, including either of two successive result writes. -/
theorem writer_apart (banks cells : Nat) (stack : 0<banks) (outer : Layout (size banks cells) frame)
    (v : Layout Width frame) (outside : before v outer) (dst : Fin 8→Fin frame) :
    WriteApart (((store banks cells).embed outer).writer stack v dst) := by
  let b : Fin banks := ⟨0,stack⟩
  let s := store banks cells
  let w := (s.embed outer).writer stack v dst
  have each (i : Fin cells) : before v (w.slots i) := outside_embedding outer ((s.bank b).slots i) v outside
  have pair : ((List.finRange cells).map w.slots).Pairwise before := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange cells).imp
    intro i j ne
    exact embedding_before outer _ _ (slots_before b i j ne)
  exact {
    valueReg := fun i => outside_embedding outer (s.register i) v outside
    regs := fun i j ne => embedding_before outer _ _ (registers_before banks cells i j ne)
    slots := List.pairwise_cons.mpr ⟨fun r mem => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem; exact each i,pair⟩
    countSlot := fun i => embedding_before outer _ _ (count_slot_before b i)
    regSlot := fun r i => embedding_before outer _ _ (register_slot_before r b i)
    regCount := fun r => embedding_before outer _ _ (register_count_before r b cells) }

theorem stable_pin {s : MachineStore n banks cells} (outer : Layout n frame) (stack : 0<banks)
    (v : Layout Width frame) (dst : Fin 8→Fin frame) (pin : Fin n) (h : unrelated s ⟨0,stack⟩ pin) :
    stable ((s.embed outer).writer stack v dst) (outer.pin pin) := by
  obtain ⟨regs,count,slots⟩ := h
  constructor
  · intro i; change (outer.localPin (outer.pin pin)).bind _ = none
    rw [outer.read_pin,Option.bind_some]; exact regs i
  constructor
  · change (outer.localPin (outer.pin pin)).bind _ = none
    rw [outer.read_pin,Option.bind_some]; exact count
  · intro i; change (outer.localPin (outer.pin pin)).bind _ = none
    rw [outer.read_pin,Option.bind_some]; exact slots i

theorem writer_metadata (banks cells : Nat) (stack : 0<banks) (outer : Layout (size banks cells) frame)
    (v : Layout Width frame) (dst : Fin 8→Fin frame) :
    MetadataApart (((store banks cells).embed outer).writer stack v dst) where
  present := stable_pin outer stack v dst _ (present_free _ cells)
  width i := stable_pin outer stack v dst _ (width_free _ cells i)
  variableWidth := stable_pin outer stack v dst _ (variable_free _ cells)
  capacity i := stable_pin outer stack v dst _ (capacity_free _ cells i)

theorem stable_instruction (banks cells : Nat) (stack : 0<banks) (outer : Layout (size banks cells) frame)
    (v : Layout Width frame) (dst : Fin 8→Fin frame) (byte : Fin 16) (bit : Fin 8) :
    stable (((store banks cells).embed outer).writer stack v dst) (outer.pin (instructionByte banks cells byte bit)) :=
  stable_pin outer stack v dst _ (instruction_free _ cells byte bit)

theorem stable_outside (s : MachineStore n banks cells) (outer : Layout n frame) (stack : 0<banks)
    (v : Layout Width frame) (dst : Fin 8→Fin frame) (j : Fin frame) (outside : outer.localPin j=none) :
    stable ((s.embed outer).writer stack v dst) j := by
  refine ⟨fun i => ?_,?_,fun i => ?_⟩ <;> change (outer.localPin j).bind _ = none <;> rw [outside]; all_goals rfl

end RegScript.NanoBase.OperandFrame.StoreFrame
