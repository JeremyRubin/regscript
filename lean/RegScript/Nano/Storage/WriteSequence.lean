import RegScript.Nano.Circuit.MachineStore

namespace RegScript.NanoBase.OperandFrame
open ReleaseMachine

/-- The directory header must stay live when any destination writes.
Its metadata pins can be shared by successive instructions. -/
def stable (w : WriteInputs frame cells) (j : Fin frame) : Prop :=
  (∀ r, (w.register r).localPin j = none) ∧
  w.count.localPin j = none ∧ ∀ i, (w.slots i).localPin j = none

theorem written_other (w : WriteInputs frame cells) (f : Frame frame) (d : Destination)
    (j : Fin frame) (h : stable w j) : written w f d j = f j := by
  cases d with
  | register r => simp [written,Layout.put,h.1]
  | stack count =>
    simp only [written,Layout.put,h.2.1]
    apply shifted_other
    intro r mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
    exact h.2.2 i

structure MetadataApart (w : WriteInputs frame cells) : Prop where
  present : stable w w.stackPresent
  width : ∀ i, stable w (w.width i)
  variableWidth : stable w w.variableWidth
  capacity : ∀ i, stable w (w.capacity i)

private theorem count_limit (w : WriteInputs frame cells) (f : Frame frame) (len c : Nat)
    (ok : (pushAction w len).eval f = some (.stack c)) :
    c < cells ∧ c+1 < 2^64 := by
  have lim : number f w.capacity < 2^64 := (CandidateProbe.bits _).isLt
  simp only [pushAction,Route.eval] at ok
  repeat' split at ok
  all_goals simp_all only [reduceCtorEq,Route.eval]
  all_goals repeat' split at *
  all_goals simp_all only [Option.some.injEq,Destination.stack.injEq,reduceCtorEq] <;> omega

private theorem selected_limit (w : WriteInputs frame cells) (f : Frame frame) (c : Nat)
    (h : (destination w).eval f = some (.stack c)) : c < cells ∧ c+1 < 2^64 := by
  simp only [destination,Route.eval] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · simp [Route.eval] at h
  · exact count_limit _ _ _ _ h

private theorem stack_length (w : WriteInputs frame cells) (f : Frame frame) :
    (stackValues w f).length = min (number f w.count.pin) cells := by simp [stackValues]

theorem holds_after (w : WriteInputs frame cells) (f g : Frame frame) (st : State)
    (apart : WriteApart w) (metadata : MetadataApart w) (ok : WriteHolds w f st)
    (step : run (write w) f = some g) : WriteHolds w g (snapshot w g st) := by
  rw [write_eq _ _ apart.valueReg apart.slots] at step
  cases move : (destination w).eval f with
  | none => rw [move] at step; contradiction
  | some d =>
    rw [move,Option.map_some,Option.some.injEq] at step
    subst g
    let g := written w f d
    have pre : g w.stackPresent = f w.stackPresent := written_other _ _ _ _ metadata.present
    have var : g w.variableWidth = f w.variableWidth := written_other _ _ _ _ metadata.variableWidth
    have same {k : Nat} (p : Fin k → Fin frame) (off : ∀ i, stable w (p i)) : number g p = number f p :=
      congrArg (fun v : Frame k => (CandidateProbe.bits v).toNat) (funext fun i => written_other _ _ _ _ (off i))
    change WriteHolds w g (snapshot w g st)
    cases head : st.banks with
    | nil =>
      exact ⟨fun _ => rfl, by simpa [snapshot,head,pre] using ok.present.trans (by simp [head]),
        by simp [snapshot,head],by simp [snapshot,head],by simp [snapshot,head],by simp [snapshot,head],
        by simp [snapshot,head],by simp [snapshot,head]⟩
    | cons b bs =>
      have hd : st.banks.head?=some b := by simp [head]
      have old : number f w.count.pin ≤ cells := by
        have k := congrArg List.length (ok.values b hd)
        rw [stack_length,←ok.count b hd] at k; omega
      have bound : number g w.count.pin ≤ cells := by
        cases d with
        | register r =>
          have sameCount : w.count.get (written w f (.register r)) = w.count.get f := by
            funext i; simp [written,Layout.get,Layout.put,before_symm _ _ (apart.regCount r) i]
          have eq : number (written w f (.register r)) w.count.pin = number f w.count.pin :=
            congrArg (fun v : Frame 64 => (CandidateProbe.bits v).toNat) sameCount
          change number (written w f (.register r)) w.count.pin ≤ cells
          rw [eq]; exact old
        | stack c =>
          obtain ⟨cap,lim⟩ := selected_limit _ _ _ move
          change number (written w f (.stack c)) w.count.pin ≤ cells
          rw [count_stack _ _ _ lim]; omega
      have hd' : (snapshot w g st).banks.head? = some {b with values := stackValues w g} := by simp [snapshot,head]
      refine ⟨fun _ => rfl,(pre.trans ok.present).trans (by rw [hd,hd'];rfl),?_,?_,?_,?_,?_,?_⟩
      all_goals intro b' eq; rw [hd',Option.some.injEq] at eq; subst b'
      · exact (stack_length w g).trans (Nat.min_eq_left bound) |>.symm
      · rfl
      · exact (same w.width metadata.width).trans (ok.width b hd)
      · exact var.trans (ok.varWidth b hd)
      · exact (same w.capacity metadata.capacity).trans (ok.capacity b hd)
      · exact ok.room b hd

end RegScript.NanoBase.OperandFrame
