import RegScript.Nano.Arithmetic.ProductInputs

namespace RegScript.NanoBase.OperandFrame.ProductALU
open CandidateProbe ControlBranch

/-- The two circuits run in the same temporary region. Only its
capacity is needed when laying out the caller's persistent state. -/
private opaque gates : {n : Nat // ∀ acc, (circuit acc).size ≤ n} :=
  ⟨max (circuit false).size (circuit true).size, by
    intro acc; cases acc
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _⟩

abbrev width := inputWidth + PacketWidth + gates.val

def inputs : Layout inputWidth width := .slice 0 (by unfold width;omega)
def output : Layout PacketWidth width := .slice inputWidth (by unfold width;omega)
def scratch (acc : Bool) : Layout (circuit acc).size width :=
  .slice (inputWidth + PacketWidth) (Nat.add_le_add_left (gates.property acc) _)

def low : Layout Width PacketWidth := .slice 0 (by unfold PacketWidth;omega)
def high : Layout Width PacketWidth := .slice Width (by unfold PacketWidth;omega)
def valid : Fin PacketWidth := ⟨1+(Width+Width),by unfold PacketWidth;omega⟩
def wide : Fin PacketWidth := ⟨Width+Width,by unfold PacketWidth;omega⟩

private theorem project (f : Frame PacketWidth) (start : Nat) (fit : start+Width ≤ PacketWidth) :
    (bits f).extractLsb' start Width = bits ((Layout.slice start fit).get f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<Width) = true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨start+i,by omega⟩ : Fin PacketWidth),bits_at _ ⟨i,hi⟩]
  rfl

theorem fields (out : Layout PacketWidth m) (f : Frame m) :
    ValueALU.packet (bits (out.get f)) =
      if f (out.pin valid) then some (valueOf (out.inside low) f,
        if f (out.pin wide) then some (valueOf (out.inside high) f) else none) else none := by
  unfold ValueALU.packet
  rw [bits_at _ (⟨1+(ValueProgram.Width+ValueProgram.Width),valid.isLt⟩ : Fin PacketWidth),bits_at _ (⟨ValueProgram.Width+ValueProgram.Width,wide.isLt⟩ : Fin PacketWidth),project _ 0 (by unfold PacketWidth;omega),
    project _ Width (by unfold PacketWidth;omega)]
  simp only [valueOf,Layout.inside_get,low,high]
  rw [←ValueProgram.read_frame,←ValueProgram.read_frame]
  rfl

def evaluate (acc : Bool) (src : Layout n m) (p : Inputs n cells) (area : Layout width m)
    (code : Fin 4 → BytePins m) : Plan m :=
  .seq (gather src p (area.inside inputs) code (indices acc))
    (.action (compute acc pins (area.inside inputs) (area.inside (scratch acc)) (area.inside output)))

private theorem outside (area : Layout width m) (part : Layout k width) (j : Fin m)
    (off : area.localPin j = none) : (area.inside part).localPin j = none := by
  change (area.localPin j).bind _ = none
  rw [off];rfl

private theorem disjoint {a b i j : Nat} {ha : a+i ≤ width} {hb : b+j ≤ width}
    (sep : a+i ≤ b ∨ b+j ≤ a) :
    before (Layout.slice a ha) (Layout.slice b hb) := by
  intro x; have := x.isLt; simp [Layout.slice];omega

private theorem compose (read : Plan m) (alu : Body m) (f : Frame m)
    (failure : Prop) (success : Frame m → Prop)
    (step : match eval read f with
      | none => failure
      | some t => ∃ g, run alu t=some g ∧ success g) :
    match eval (.seq read (.action alu)) f with
    | none => failure
    | some g => success g := by
  rw [eval]
  cases hit : eval read f with
  | none => rw [hit] at step; exact step
  | some t =>
    rw [hit] at step
    obtain ⟨g,ran,done_⟩ := step
    simp only [Option.bind_some,eval,ran,done_]

theorem evaluate_eq (acc : Bool) (src : Layout n m) (p : Inputs n cells) (area : Layout width m)
    (code : Fin 4 → BytePins m) (f : Frame m) (tags : Fin 4 → UInt8)
    (wire : ∀ i ∈ indices acc, octet f (code i)=tags i)
    (off : before src area) (safe : ∀ i j, area.localPin (code i j) = none) :
    let value := result acc (readAt p (src.get f) ∘ tags)
    match eval (evaluate acc src p area code) f with
    | none => value = none
    | some g => ValueALU.packet (bits ((area.inside output).get g)) = value ∧
      ∀ j, area.localPin j = none → g j = f j := by
  have captured := gather_eq src p (area.inside inputs) code tags (indices acc)
    (fun j => outside area inputs _ (off j)) (fun i j => outside area inputs _ (safe i j)) f wire
  unfold evaluate
  apply compose _ _ _ (result acc (readAt p (src.get f) ∘ tags)=none)
    (fun g => ValueALU.packet (bits ((area.inside output).get g)) =
      result acc (readAt p (src.get f) ∘ tags) ∧ ∀ j, area.localPin j=none → g j=f j)
  cases step : eval (gather src p (area.inside inputs) code (indices acc)) f with
  | none =>
    rw [step] at captured
    exact result_missing acc _ captured
  | some t =>
    rw [step] at captured
    obtain ⟨fit,same⟩ := saved_inputs acc p (src.get f) tags _ captured.1
    have first : before inputs (scratch acc) := disjoint (.inl (by omega))
    have second : before (scratch acc) output := disjoint (.inr (Nat.le_refl _))
    obtain ⟨g,ran,value,_,kept⟩ := compute_eq acc pins (area.inside inputs)
      (area.inside (scratch acc)) (area.inside output) t fit
      (embedding_before area _ _ first) (embedding_before area _ _ second)
    exact ⟨g,ran,value.trans same,fun j h => (kept j (outside area output j h)
      (outside area (scratch acc) j h)).trans (captured.2.2 j (outside area inputs j h))⟩

end RegScript.NanoBase.OperandFrame.ProductALU
