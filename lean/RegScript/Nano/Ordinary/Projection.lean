import RegScript.Nano.Ordinary.Frame

namespace RegScript.NanoBase.OrdinaryFrame
open OperandFrame CandidateProbe

/-- The published counter and value layouts are the two fields of the
accepted circuit packet. Their unused pins can contain any values. -/
def observed (op : OrdinaryRow.Op) (f : Frame (width op)) :=
  (ExecMeter.unpack (bits ((next op).get f)),valueOf (row op) f)

private theorem down (p : Layout n m) (f : Frame m) (start w : Nat) (inside : start+w≤n) :
    (bits (p.get f)).extractLsb' start w = bits (fun i : Fin w =>
      p.get f ⟨start+i.val,by have := i.isLt;omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<w)=true from decide_eq_true hi,Bool.true_and,
    bits_at _ ⟨start+i,by omega⟩,bits_at _ ⟨i,hi⟩]

theorem packet (op : OrdinaryRow.Op) (f : Frame (width op)) :
    OrdinaryRow.observe (bits ((out op).get f)) = if f ((out op).pin 128) then some (observed op f) else none := by
  let v := bits ((out op).get f)
  have ok : (v.extractLsb' 0 129).getLsbD 128=f ((out op).pin 128) := by
    rw [BitVec.getLsbD_extractLsb',show decide (128<129)=true from rfl,Bool.true_and,Nat.zero_add];exact bits_at ((out op).get f) (128 : Fin OrdinaryRow.PacketWidth)
  have meter : (v.extractLsb' 0 129).extractLsb' 0 128=bits ((next op).get f) := by
    rw [BitVec.extractLsb'_extractLsb'_of_le (by decide),down _ _ 0 128 (by decide)]
    rfl
  have val : v.extractLsb' 129 Width=bits ((row op).get f) := by
    rw [down _ _ 129 Width (by decide)]
    apply congrArg bits;funext i
    apply congrArg f;apply Fin.ext;change InputWidth+(129+i.val)=InputWidth+129+i.val;omega
  change (if (v.extractLsb' 0 129).getLsbD 128 then some (ExecMeter.unpack ((v.extractLsb' 0 129).extractLsb' 0 128)) else none).map
    (fun c => (c,ValueProgram.read (v.extractLsb' 129 Width))) = _
  rw [ok,meter,val,show ValueProgram.read (bits ((row op).get f))=valueOf (row op) f from ValueProgram.read_frame _]
  split <;> rfl

theorem calculated (op : OrdinaryRow.Op) (f : Frame (width op))
    (hx : (ValueProgram.read (bits fun i => (args op).get f (ports.left i))).length≤520)
    (hy : OrdinaryRow.binary op=true → (ValueProgram.read (bits fun i => (args op).get f (ports.right i))).length≤520) :
    (run (calculate op) f).map (observed op) = OrdinaryRow.expected op ports ((args op).get f) := by
  rw [←calculate_eq op f hx hy]
  cases h : run (calculate op) f with
  | none => rfl
  | some g =>
    simp only [Option.map_some,Option.bind_some,packet]
    have admitted : g ((out op).pin 128)=true := by
      unfold calculate OrdinaryRow.call at h
      simp only [run] at h
      have good (x : Option (Frame (width op))) (result : x.bind (fun v => if v ((out op).pin 128) then some v else none)=some g) : g ((out op).pin 128)=true := by
        cases x with
        | none => contradiction
        | some t =>
          simp only [Option.bind_some] at result
          split at result
          · cases result;assumption
          · contradiction
      exact good _ h
    rw [if_pos admitted]

end RegScript.NanoBase.OrdinaryFrame
