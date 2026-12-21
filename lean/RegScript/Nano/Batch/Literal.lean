import RegScript.Nano.Batch.Header

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkBatch
open ControlBranch CandidateProbe OperandFrame

def advance (p : Ports n m bs cs) (f : Frame m) (next dst : Nat) : Frame m :=
  let cursor := (byteCursor p.scratch).put f (fun i => next.testBit i.val)
  (destination p.scratch).put cursor (fun i => dst.testBit i.val)

def continueAfter (p : Ports n m bs cs) (call : Nat → Layout 8 m → Plan m) (g : Frame m) (dst argc : Nat) : Option (Frame m) :=
  if dst+1=argc then
    let id := TapeInvocation.readWord g (routineId p.scratch).pin
    if id≤254 then eval (call id (visitOrdinal p.scratch)) g else none
  else some g

private def setNumber (dst : Layout k m) (x : Nat) : Body m :=
  dst.link (Product.constant fun i => x.testBit i.val)

private theorem setNumber_eq (dst : Layout k m) (v : Nat) (f : Frame m) :
    run (setNumber dst v) f=some (dst.put f (fun i => v.testBit i.val)) := by
  rw [setNumber,Layout.link_eq,Product.constant_eq];rfl

private theorem update (p : Ports n m bs cs) (g : Frame m) (next dst : Nat) :
    run ((setNumber (byteCursor p.scratch) next).seq (setNumber (destination p.scratch) dst)) g=some (advance p g next dst) := by
  rw [run,setNumber_eq,Option.bind_some,setNumber_eq];rfl

private theorem continue_eq (p : Ports n m bs cs) (call : Nat → Layout 8 m → Plan m) (g : Frame m) (dst argc : Nat) :
    eval (if dst+1=argc then Plan.word (routineId p.scratch).pin 254 (fun id => call id (visitOrdinal p.scratch)) else TapeWalk.skip) g =
      continueAfter p call g dst argc := by
  by_cases done_ : dst+1=argc <;> simp only [continueAfter,done_,if_true,if_false] <;> rfl

private theorem endStep (x : Option α) : x.bind some=x := by cases x <;> rfl

/-- Decode a literal's length, charge by its live byte length, write
the exact value and advance to the next argument or routine call. -/
theorem literal (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (bankStart count off stopAt argc : Nat) (dst : Fin 15) (size : Nat) (wire suffix code : List UInt8) (f : Frame m)
    (mode : octet f (getByte p off)=0) (parsed : ReleaseBatch.u32 wire=some (size,suffix)) (fits : size≤520)
    (field : wire.length-suffix.length≤stopAt-(off+1)) (room : stopAt-(off+1)≤wire.length)
    (data : ∀ j (ok : j<stopAt-(off+1)),octet f (getByte p (off+1+j))=wire[j]'(by omega))
    (limit : off+1+(wire.length-suffix.length)+size≤stopAt) (inCode : stopAt≤code.length)
    (apart : before p.source (p.state.inside ((StoreFrame.store bs cs).register dst)))
    (kept : ∀ g,run (fee (1+(size+7)/8) 0) f=some g → UlebSelect.Encoded p.bytes (p.source.get g) code) :
    let dstRow := p.state.inside ((StoreFrame.store bs cs).register dst)
    let start := off+1+(wire.length-suffix.length)
    let value := (code.drop start).take size
    eval (argument p fee call bankStart count off stopAt dst.val argc) f=
      (run (fee (1+(size+7)/8) 0) f).bind (fun g =>
        let stored := dstRow.put g (BankProgram.encodeValue 520 value)
        continueAfter p call (advance p stored (start+size) (dst.val+1)) dst.val argc) := by
  let dstRow := p.state.inside ((StoreFrame.store bs cs).register dst)
  let start := off+1+(wire.length-suffix.length)
  dsimp only
  rw [argument,dif_pos dst.isLt,TapeInvocation.selectWord _ _ 0 _ _ (congrArg UInt8.toNat mode) (Nat.zero_le _),if_pos rfl]
  change eval (.uleb (fun j => getByte p (off+1+j)) (stopAt-(off+1)) 520 _) f=_
  rw [TapeField.select _ wire suffix size 520 _ _ f parsed fits field room data,if_neg (Nat.not_lt_of_ge limit)]
  let work := fun g => eval (if dst.val+1=argc then Plan.word (routineId p.scratch).pin 254 (fun id => call id (visitOrdinal p.scratch)) else TapeWalk.skip) g
  change ((run (fee (1+(size+7)/8) 0) f).bind fun g =>
    (run (p.source.load dstRow (LiteralRow.pins p.bytes start size) (List.finRange _)) g).bind fun z =>
      (((run ((setNumber (byteCursor p.scratch) (start+size)).seq (setNumber (destination p.scratch) (dst.val+1))) z).bind work).bind some))=_
  cases paid : run (fee (1+(size+7)/8) 0) f with
  | none => simp only [Option.bind_none]
  | some g =>
    have slots := LiteralRow.pins_eq p.bytes _ code (kept g paid) start size fits (by omega)
    have copied := Layout.load_all p.source dstRow apart (LiteralRow.pins p.bytes start size) g
    rw [slots] at copied
    simp only [Option.bind_some,copied,update,endStep]
    apply continue_eq

end RegScript.NanoBase.WalkBatch
