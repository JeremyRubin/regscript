import RegScript.Nano.Curve.Save
import RegScript.Nano.Program.FramedPolicy
import RegScript.Nano.Walk.Meter

namespace RegScript.NanoBase.WalkCurve
open OperandFrame CandidateProbe ControlBranch ReleaseMachine

theorem byteWord (p : BytePins m) (f : Frame m) (cap : Nat) (b : UInt8) (k : Nat → Plan m) (read : octet f p=b) :
    eval (.word p cap k) f=if b.toNat≤cap then eval (k b.toNat) f else none := by
  change (if (octet f p).toNat≤cap then _ else _)=_
  rw [←read];rfl

theorem namedLoad (t : Layout width m) (fee : Nat → Body m) (code : UlebSelect.BytePins m) (pc : Nat)
    (f : Frame m) (id : Fin 2) (zero : octet f (code (pc+2))=0)
    (read : octet f (code (pc+3))=id.val.toUInt8) :
    eval (load t fee code pc 4) f=some ((mode t).put f fun k => id.val.testBit k.val) := by
  rw [load,byteWord _ _ _ _ _ zero,if_pos (by decide)]
  change eval (.word (code (pc+3)) 1 (fun j => .action (setMode t j))) f=_
  rw [byteWord _ _ _ _ _ read]
  have small : id.val.toUInt8.toNat=id.val := by simp;have := id.isLt;omega
  rw [small,if_pos (by have := id.isLt;omega)]
  exact setMode_eq .. 

def cost (w : Nat) := VM.units (1+6*w)+4*(VM.units w)^2

def fieldsAt (code : UlebSelect.BytePins m) (pc w : Nat) (f : Frame m) :=
  (List.range (6*w)).map fun j => octet f (code (pc+3+j))

theorem explicitLoad (t : Layout width m) (fee : Nat → Body m) (code : UlebSelect.BytePins m) (pc : Nat)
    (f : Frame m) (b : UInt8) (pos : 0<b.toNat) (fit : b.toNat≤66)
    (read : octet f (code (pc+2))=b) (off : ∀ j k,t.localPin (code (pc+3+j) k)=none) :
    eval (load t fee code pc (3+6*b.toNat)) f=(run (fee (cost b.toNat)) f).bind fun g =>
      if VM.validDomain b.toNat (fieldsAt code pc b.toNat g) then
        some ((mode t).put (saveFrame t code (pc+3) b.toNat fit g) fun k => (1+b.toNat).testBit k.val)
      else none := by
  rw [load,byteWord _ _ _ _ _ read,if_pos fit,if_neg (by omega : ¬b.toNat=0),dif_pos ⟨fit,rfl⟩]
  apply congrArg (Option.bind (run (fee (cost b.toNat)) f));funext g
  let raw := (List.range (6*b.toNat)).map fun j => code (pc+3+j)
  change ((CurvePorts.domain b.toNat raw .skip .reject).evaluate g).bind _=_
  rw [CurvePorts.domain_result]
  have fields : raw.map (octet g)=fieldsAt code pc b.toNat g := by simp only [raw,fieldsAt,List.map_map];rfl
  rw [fields]
  cases accepted : VM.validDomain b.toNat (fieldsAt code pc b.toNat g) with
  | false => rfl
  | true =>
    change (run (save t code (pc+3) b.toNat fit) g).bind _=_
    rw [save_eq _ _ _ _ _ _ off];exact setMode_eq ..

theorem namedSource (host : ReleaseMachine.Host) (os : List Nat) (pc : Nat) (h : UInt8) (st : State) (id : Fin 2)
    (hdr : h.toNat/16=11) : ReleaseMachine.ordinary host os pc h [35,0,id.val.toUInt8] st=
      some {st with code:=[],curve:=.named id} := by
  rw [FramedPolicy.ordinary _ _ _ _ _ _ _ hdr (by decide)]
  have pair : id=0 ∨ id=1 := by have := id.isLt;apply Or.imp (fun e => Fin.ext e) (fun e => Fin.ext e);omega
  rcases pair with rfl|rfl <;>rfl

end RegScript.NanoBase.WalkCurve
