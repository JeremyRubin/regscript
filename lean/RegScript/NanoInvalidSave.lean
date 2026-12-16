import RegScript.NanoTransactionInstallation
import RegScript.NanoTransactionFramed
import RegScript.NanoTransactionRoute

set_option maxHeartbeats 800000
namespace RegScript.NanoBase.RawSpend
open CandidateProbe OperandFrame ControlBranch TransactionFields WalkTransaction ReleaseMachine TapeWalk MountedTrace

private theorem wordByte (pins : Fin 8 → Fin m) (x : UInt8) (k : Nat → Plan m) (f : Frame m)
    (got : octet f pins=x) : eval (.word pins 255 k) f=eval (k x.toNat) f := by
  change (if (octet f pins).toNat≤255 then eval (k (octet f pins).toNat) f else none)=_
  rw [got,if_pos (by have := x.toNat_lt;omega)]

private theorem invalidBody {t : Shape} {a : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total t*8) m) (leaf : Fin 32 → BytePins m) (ann : Fin (a.getD 0) → BytePins m)
    (short : 8≤bs) (len : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m) (next : UInt8 → Nat → Nat → Plan m)
    (h : UInt8) (pc : Nat) (f : Frame m) (family : h.toNat/16=11) (dst : UInt8) (out : 15≤dst.toNat)
    (cmd : octet f (code p (pc+1))=0x1b) (tag : octet f (code p (pc+2))=0xfe) (byte : octet f (code p (pc+3))=dst) :
    eval (WalkTransaction.plan p w raw leaf ann short len here next h pc 4) f=none := by
  rw [WalkTransaction.plan,if_neg (by omega),if_pos family,wordByte _ _ _ _ cmd]
  change eval (.word (code p (pc+2)) 255 _) f=none
  rw [wordByte _ _ _ _ tag]
  change (if (octet f (code p (pc+3))).toNat≤14 then _ else none)=none
  rw [byte,if_neg (by omega)]

private theorem invalidSource (host : ReleaseMachine.Host) (os : List Nat) (off dst : Nat) (reg : UInt8)
    (bad : 15≤reg.toNat) (st : ReleaseMachine.State) :
    sourcePolicy host os off dst {st with code:=[0x1b,0xfe,reg]}=none := by
  rw [sourcePolicy_eq]
  have invalid : ¬reg<15 := by change ¬reg.toNat<15;omega
  simp [ReleaseMachine.policy,selectSite,CSource.ReleaseEffects.choose_eq,effects,codeByte,bind,StateT.bind,
    pure,StateT.pure,guard,invalid,failure,StateT.failure]

set_option maxRecDepth 8192 in
theorem invalidSaveAtom (s : PresentedFrame.Shape) (t : Shape) (i : Input s (TransactionArm.extra t))
    (refs os) (f : Frame (TransactionArm.M t s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (base pc len count depth : Nat) (h dst : UInt8) (family : h.toNat/16=11) (bad : 15≤dst.toNat)
    (defs : Bool) (call : Call (TransactionArm.M t s)) (token : reader i pc len refs.length=.atom count (.ordinary h [0x1b,0xfe,dst]))
    (host : ReleaseMachine.Host) :
    let extra := TransactionArm.extra t
    let span := TransactionArm.span t
    let arm := PresentedWalk.arms s 64 cells span (by decide) (PresentedExecution.handlers s cells extra (handlers t s))
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os (pc-base) h [0x1b,0xfe,dst] st) := by
  dsimp only
  obtain ⟨wid,raw⟩ := ordinaryPins i refs os f st old token
  let tape := ports s (TransactionArm.extra t)
  have hd : octet f (tape.bytes pc)=h := raw 0 (by simp)
  have op : octet f (tape.bytes (pc+1))=0x1b := raw 1 (by simp)
  have sel : octet f (tape.bytes (pc+2))=0xfe := raw 2 (by simp)
  have reg : octet f (tape.bytes (pc+3))=dst := raw 3 (by simp)
  have rejected := invalidBody (t:=t) (a:=s.annex) (TransactionArm.ports t s)
    ((TransactionArm.mounted t s).inside (TransactionArm.cache t)) ((TransactionArm.mounted t s).inside (TransactionArm.raw t))
    (TransactionArm.leaf t s) (TransactionArm.annex t s) (by decide) (TransactionArm.word t s DirectoryMachine.mainSize)
    (TransactionArm.here t s) (TransactionArm.next t s) h pc f family dst bad op sel reg
  rw [rawPolicyRoute s t defs call pc count refs depth f h 0x1b family (.inl rfl) hd op,show count=4 from wid,TransactionArm.selected,rejected]
  apply framedPolicy (r:=fun (_ : Frame (TransactionArm.M t s)) (_ : Unit × ReleaseMachine.State) => False) host os (pc-base) h _ st family
  · rw [invalidSource _ _ _ _ _ bad];exact .none
  · intro _ _ _ no;exact no.elim

end RegScript.NanoBase.RawSpend
