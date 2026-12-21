import RegScript.Nano.Batch.Stage

namespace RegScript.NanoBase.WalkBatch
open ControlBranch CandidateProbe

private def number (slot : Layout k m) (f : Frame m) (x : Nat) := slot.put f (fun i => x.testBit i.val)

def opened (p : Ports n m bs cs) (f : Frame m) (id argc next : Nat) : Frame m :=
  let g := number (routineId p.scratch) f id
  let h := number (argumentCount p.scratch) g argc
  let z := number (destination p.scratch) h 0
  number (byteCursor p.scratch) z next

private def setNumber (slot : Layout k m) (x : Nat) := slot.link (Product.constant fun i => x.testBit i.val)

private theorem setNumber_eq (slot : Layout k m) (x : Nat) (f : Frame m) :
    run (setNumber slot x) f=some (number slot f x) := by rw [setNumber,Layout.link_eq,Product.constant_eq];rfl

/-- Decode a record ID from its physical canonical ULEB, charge one
dispatch and install its state. A zero-arity record calls immediately. -/
theorem header_eq (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (arities routines off finish : Nat) (f : Frame m) (wire suffix : List UInt8) (id argc : Nat)
    (room : routines≤255) (live : id<routines) (size : argc≤15)
    (parsed : ReleaseBatch.u32 wire=some (id,suffix))
    (field : wire.length-suffix.length≤finish-off) (endPos : finish-off≤wire.length)
    (data : ∀ j (ok : j<finish-off),octet f (getByte p (off+j))=wire[j]'(by omega))
    (count : TapeInvocation.readWord f (getByte p (arities+id))=argc) :
    eval (header p fee call arities routines off finish) f =
      (run (fee 1 1) f).bind (fun paid =>
        let z := opened p paid id argc (off+(wire.length-suffix.length))
        if argc=0 then eval (call id (visitOrdinal p.scratch)) z else some z) := by
  unfold header
  change eval (.uleb (fun j => getByte p (off+j)) (finish-off) 254 _) f=_
  rw [TapeField.select _ wire suffix id 254 (finish-off) _ f parsed (by omega) field endPos data,if_neg (by omega),
    TapeInvocation.selectWord _ _ _ _ _ count size]
  let off' := off+(wire.length-suffix.length)
  let next := if argc=0 then call id (visitOrdinal p.scratch) else TapeWalk.skip
  change ((run (fee 1 1) f).bind fun paid =>
    (run (setNumber (routineId p.scratch) id) paid).bind fun g =>
      (run (setNumber (argumentCount p.scratch) argc) g).bind fun h =>
        (run (setNumber (destination p.scratch) 0) h).bind fun z =>
          (run (setNumber (byteCursor p.scratch) off') z).bind fun out => (eval next out).bind some)=_
  cases cost : run (fee 1 1) f with
  | none => rfl
  | some g =>
    simp only [Option.bind_some,setNumber_eq,opened,next]
    by_cases noArgs : argc=0
    · simp only [if_pos noArgs]
      generalize eval (call id (visitOrdinal p.scratch)) _ = output
      cases output <;> rfl
    · rw [if_neg noArgs,if_neg noArgs];rfl

end RegScript.NanoBase.WalkBatch
