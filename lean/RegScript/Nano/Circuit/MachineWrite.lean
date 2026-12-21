import RegScript.Nano.Stack.PushedStore
import RegScript.Nano.Storage.StoreRegister
import RegScript.Nano.Storage.WriteInsertion
import RegScript.Nano.Storage.WriteDestination

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine

/-- The full state relation after either physical destination, for any
caller and for every installed bank and every occupied age. -/
theorem after_write (bs cs : Nat) (stack : 0<bs) (state : Layout (size bs cs) m)
    (src : Layout Width m) (dst : Fin 8→Fin m) (f g : Frame m) (st : State)
    (old : StoreHolds (store bs cs) (state.get f) st) (apart : before src state)
    (live_ : src.get f live=true) :
    let w := ((store bs cs).embed state).writer stack src dst
    run (OperandFrame.write w) f=some g → StoreHolds (store bs cs) (state.get g) (snapshot w g st) := by
  let w := ((store bs cs).embed state).writer stack src dst
  let b : Fin bs := ⟨0,stack⟩
  have sep := writer_apart bs cs stack state src apart dst
  have rep : WriteHolds w f st := (old.embed state f).writer _ stack src dst
  change run (OperandFrame.write w) f=some g → _
  intro step
  rw [write_eq w f sep.valueReg sep.slots] at step
  cases pick : (destination w).eval f with
  | none => rw [pick] at step; contradiction
  | some d =>
    rw [pick,Option.map_some,Option.some.injEq] at step; subst g
    cases d with
    | register r =>
      rw [register_snapshot w f st sep rep r]
      change StoreHolds _ (state.get ((state.inside ((store bs cs).register r)).put f (src.get f))) _
      rw [Layout.inside_put,Layout.get_put]
      exact after_register bs cs _ _ old r _
    | stack c =>
      obtain ⟨v,tail,installed,rfl,room⟩ := stack_chosen w f st rep c pick
      have has : st.banks[b.val]?=some v := by simp [b,installed]
      have cap := old.room b v has
      have space : v.values.length<cs := by omega
      have cap64 : number f w.capacity<2^64 := (CandidateProbe.bits _).isLt
      rw [rep.capacity v (by simp [installed])] at cap64
      have bound : v.values.length+1<2^64 := by omega
      rw [stack_snapshot w f st sep rep v tail installed space bound]
      have ins := written_insertion w f v.values.length space sep live_
      have physical : firstSlots w v.values.length=WalkBank.rows state (bank b cs) (v.values.length+1) := by
        simp only [firstSlots,WalkBank.rows,liveAges_eq,List.map_take];rfl
      rw [physical] at ins
      have result := after_push state b src f _ st v old has room ins
      rw [show w.value=src from rfl]
      simpa only [b,installed,List.set_cons_zero] using result

end RegScript.NanoBase.OperandFrame.StoreFrame
