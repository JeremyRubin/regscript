import RegScript.NanoGatherAll
import RegScript.NanoFieldCharge
import RegScript.NanoDigitsSource
import RegScript.NanoFieldRows

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkHashOps
open CandidateProbe OperandFrame ControlBranch ReleaseMachine WalkSegments

def joinFinish (dst : Nat) (parts : List Bytes) (st : State) :=
  FramedPolicy.finish (((do debit (VM.units parts.flatten.length); ReleaseMachine.write dst parts.flatten) : Op Unit) st)

theorem joinSource (host : Host) (os : List Nat) (pc : Nat) (h : UInt8) (args : Bytes)
    (st : State) (family : h.toNat/16=6) :
    ordinary host os pc h args st=
      (limited os.head? 520 {st with code:=args}).bind (fun q => joinFinish (h.toNat%16) q.1 q.2) := by
  have fam : (ReleaseMachine.family h).val=6 := family
  have op : execute false host os pc h=baseTarget false host os.head? (h.toNat%16) (.helper .join) := by
    simp [execute,fam,CSource.BaseExec.wire]
  rw [ordinary,op]
  simp only [baseTarget,CSource.ReleaseEffects.segments_eq,CSource.ReleaseEffects.choose_eq,effects,Bool.false_eq_true,if_false,bind,limited]
  change FramedPolicy.finish ((ReleaseMachine.segments os.head? {st with code:=args}).bind _)=_
  cases read : ReleaseMachine.segments os.head? {st with code:=args} with
  | none => rfl
  | some q =>
    rcases q with ⟨parts,t⟩
    by_cases fit : parts.flatten.length≤520
    · have hit : parts.flatten.length≤CSource.BaseValue.body.val := fit
      simp only [Option.bind_some,StateT.bind,bind,guard,if_pos fit,if_pos hit,pure];rfl
    · have hit : ¬parts.flatten.length≤CSource.BaseValue.body.val := fit
      simp only [Option.bind_some,StateT.bind,bind,guard,if_neg fit,if_neg hit,pure];rfl

end RegScript.NanoBase.WalkHashOps

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch ReleaseMachine WalkSegments WalkHashOps
private abbrev cs := RawSpend.cells

set_option allowUnsafeReducibility true in
attribute [local irreducible] StoreFrame.size RawSpend.cells PresentedScan.size MeteredCall.Size hashArea

theorem joinPublish (i : Input s extra) (regions : BorrowedRegions i) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst : Nat) (xs : Bytes) (input : Prefix (hashArea s extra) f xs) (fit : xs.length≤520) :
    let area := hashArea s extra
    let table := (data area).inside buffer
    let out := (data area).inside node
    let map := WalkFields.row xs.length (fun i j => WalkSegments.byte i ⟨j%8,by omega⟩)
    Option.Rel (holds i refs os)
      (eval ((Plan.action (table.load out map (List.finRange Width))).seq (writeNode (PresentedExecution.ports s cs extra) area (by decide) dst)) f)
      ((ReleaseMachine.write dst xs st).map Prod.snd) := by
  intro area table out map
  have byte := (prefix_encoded area f xs).mp input
  have encoded := WalkFields.row_eq xs fit (fun i j => WalkSegments.byte i ⟨j%8,by omega⟩) (table.get f) (by
    intro i hi j hj
    have read := byte i hi ⟨j,hj⟩
    simpa only [Nat.mod_eq_of_lt hj,BitVec.getLsbD,UInt8.toNat] using read)
  have copy := Layout.load_all table out (embedding_before (data area) buffer node bufferNode) map f
  rw [show (fun j => (map j).read (table.get f))=BankProgram.encodeValue 520 xs from encoded] at copy
  rw [eval,eval,copy,Option.bind_some]
  let g := out.put f (BankProgram.encodeValue 520 xs)
  have held := hashState i regions refs os f g st old (fun j off => by change area.localPin j=none at off;simp [g,out,data,Layout.put,Layout.inside,off])
  have value : valueOf out g=xs := by rw [valueOf,show out.get g=BankProgram.encodeValue 520 xs from Layout.get_put ..,BankProgram.decode_encode _ _ fit fit]
  have away := outside_embedding (data area) node (MountedSeed.store s extra) (outside_embedding area _ _ (hashStore s extra))
  rw [writeNode]
  have machine : (PresentedExecution.ports s cs extra).store=MountedSeed.store s extra := by
    simp only [PresentedExecution.ports,MountedSeed.store,cs]
  rw [machine]
  have saved := writeRow i refs os g st out (before_symm _ _ away) held dst xs value fit regions.store
  simpa only [out,g] using saved

end RegScript.NanoBase.MountedTrace
