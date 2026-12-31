import RegScript.Nano.Receipt.FinalReceipt

namespace RegScript.NanoBase.FinalReceipt
open CandidateProbe PooledEntry

private def values (z : BitVec w) : Frame w := fun i => z.getLsbD i.val
private theorem bits_values (z : BitVec w) : bits (values z) = z :=
  BitVec.eq_of_getLsbD_eq fun i h => bits_at _ ⟨i,h⟩

private abbrev Input := 65+(128+1)
private abbrev FrameSize := Input+count+161
private def src : Layout Input FrameSize := Layout.slice 0 (by unfold FrameSize; omega)
private def temp : Layout count FrameSize := Layout.slice Input (by unfold FrameSize; omega)
private def dst : Layout 161 FrameSize := Layout.slice (Input+count) (by unfold FrameSize; omega)

private def pins : Ports Input where
  entry := (Product.left 65 (128+1)).pin
  counters := (Product.right 65 (128+1)).pin ∘ (Product.left 128 1).pin
  overflow := (Product.right 65 (128+1)).pin ((Product.right 128 1).pin 0)

private def frame (e : BitVec 65) (v : BitVec 128) (o : Bool) : Frame FrameSize :=
  src.put (fun _ => false) (Product.pack (values e) (Product.pack (values v) (fun _ => o)))

def evaluate (e : BitVec 65) (v : BitVec 128) (o : Bool) : Observation :=
  let f := frame e v o
  ((runVector (body pins src temp dst) (Vector.ofFn f)).map
    (fun g => decode (bits (dst.get (readVector g))))).getD CSource.ReleasePublic.zero

theorem evaluate_eq (e : BitVec 65) (v : BitVec 128) (o : Bool) :
    evaluate e v o = observation e v o := by
  let f := frame e v o
  have apart (i : Fin Input) : temp.localPin (src.pin i)=none := by
    have h := i.isLt; simp [temp,src,Layout.slice]; omega
  have off (i : Fin count) : dst.localPin (temp.pin i)=none := by
    simp [dst,temp,Layout.slice]
  obtain ⟨g,ran,out,_⟩ := body_eq pins src temp dst f apart off
  have fields : src.get f = Product.pack (values e) (Product.pack (values v) (fun _ => o)) := Layout.get_put ..
  simp only [fields,pins,Function.comp_apply,Product.pack_left,Product.pack_right,bits_values] at out
  have read : readVector (Vector.ofFn f) = f := by funext i; simp [readVector]
  have exec := runVector_eq (body pins src temp dst) (Vector.ofFn f)
  rw [read,ran] at exec
  have observed := congrArg (fun x => (x.map (fun q => decode (bits (dst.get q)))).getD CSource.ReleasePublic.zero) exec
  simpa only [evaluate,f,Option.map_map,Function.comp_def,Option.map_some,Option.getD_some,out] using observed

def entryWord (e : Receipt) : BitVec 65 := 1#1 ++ (e.spent.toBitVec ++ e.remaining.toBitVec)

theorem observation_eq (e : Receipt) (s : ReleaseMachine.State) :
    observation (entryWord e) (ExecMeter.encode (ExecMeter.ofState s)) (decide (2^32 ≤ s.remaining)) =
      let receipt := ReleaseInterpreter.bodyReceipt e s
      ⟨true,receipt.remaining,receipt⟩ := by
  have good : (entryWord e).getLsbD 64=true := by rw [entryWord, BitVec.getLsbD_append]; rfl
  have spent : (entryWord e).extractLsb' 32 32=e.spent.toBitVec := by
    rw [entryWord, BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_left]
  have left : (entryWord e).extractLsb' 0 32=e.remaining.toBitVec := by
    rw [entryWord, BitVec.extractLsb'_append_eq_of_add_le (by decide), BitVec.extractLsb'_append_eq_right]
  simp only [observation,good,if_true,spent,left,ExecMeter.unpack_encode,ExecMeter.ofState,
    ReceiptProgram.amount_eq,ReleaseInterpreter.bodyReceipt]

def fromState (e : Receipt) (s : ReleaseMachine.State) :=
  evaluate (entryWord e) (ExecMeter.encode (ExecMeter.ofState s)) (decide (2^32 ≤ s.remaining))

theorem fromState_eq (e : Receipt) (s : ReleaseMachine.State) : fromState e s =
    let receipt := ReleaseInterpreter.bodyReceipt e s
    ⟨true,receipt.remaining,receipt⟩ := (evaluate_eq ..).trans (observation_eq e s)

end RegScript.NanoBase.FinalReceipt
