import RegScript.Nano.Hashing.HashCharge
import RegScript.Nano.Mounted.Row
import RegScript.Nano.Operand.Bounds
import RegScript.Nano.Program.FramedPolicy

namespace RegScript.NanoBase.WalkHashOps
open ReleaseMachine OperandFrame MountedTrace

def doubleValue (x : Bytes) := Hash.sha256 (Hash.sha256 x)
def hashBlocks (x : Bytes) := Compute.blocks x.length+1

private theorem hashValue_eq (host : ReleaseMachine.Host) (hash : host.context.sha256=Hash.sha256) (x : Bytes) :
    VM.hashValue host.context 14 x=some (doubleValue x) := by
  simp [VM.hashValue,hash,doubleValue,guard]

private theorem lifted (x : Option α) (st : State) : (liftM x : Op α) st=x.map (fun v => (v,st)) := by cases x <;>rfl

theorem doubleSource (host : ReleaseMachine.Host) (sha : host.context.sha256=Hash.sha256) (os : List Nat)
    (offset : Nat) (h sel : UInt8) (st : State) (fits : StoreFrame.fits bs cs st) (family : h.toNat/16=11) :
    ordinary host os offset h [14,sel] st=(ReleaseMachine.source os.head? sel {st with code:=[]}).bind fun p =>
      let fee := VM.policyHashWork 14 p.1.length
      if fee≤p.2.remaining then (ReleaseMachine.write (h.toNat%16) (doubleValue p.1) (hashPaid p.2 fee 2 (hashBlocks p.1))).map Prod.snd
      else none := by
  rw [FramedPolicy.ordinary _ _ _ h 14 [sel] _ family (by decide),show CSource.ReleaseRoute.wireArm 14=.hash from rfl]
  simp only [runArm,hash256,input,CSource.ReleaseEffects.operand_eq,ReleaseWords.operand,effects,bind,StateT.bind,codeByte,
    pure,guard,lifted,hashValue_eq host sha,Bool.false_eq_true,↓reduceIte]
  let current := {st with code:=[]}
  cases got : ReleaseMachine.source os.head? sel current with
  | none =>
    change FramedPolicy.finish ((ReleaseMachine.source os.head? sel current).bind _)=_
    rw [got];rfl
  | some pair =>
    obtain ⟨value,t⟩ := pair
    change FramedPolicy.finish ((ReleaseMachine.source os.head? sel current).bind _)=_
    rw [got,Option.bind_some]
    have clear : t.code=[] := congrArg State.code (sourceResult current fits os.head? sel value t got).2
    by_cases paid : VM.policyHashWork 14 value.length≤t.remaining
    · simp only [ReleaseMachine.debit,paid,if_true,Option.bind_some,hashCount,
        modify,modifyGet,FramedPolicy.finish]
      let next := hashPaid t (VM.policyHashWork 14 value.length) 2 (hashBlocks value)
      change ((ReleaseMachine.write (h.toNat%16) (doubleValue value) next).bind _)=(ReleaseMachine.write (h.toNat%16) (doubleValue value) next).map Prod.snd
      cases written : ReleaseMachine.write (h.toNat%16) (doubleValue value) next with
      | none => rfl
      | some x =>
        obtain ⟨⟨⟩,out⟩ := x
        have empty := (congrArg State.code (writeFields _ _ _ _ written)).trans clear
        simp [empty,guard]
    · simp only [ReleaseMachine.debit,Option.bind_some,paid,if_false,Option.bind_none];rfl

end RegScript.NanoBase.WalkHashOps
