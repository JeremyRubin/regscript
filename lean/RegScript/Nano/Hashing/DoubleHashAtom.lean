import RegScript.Nano.Transaction.Route
import RegScript.Nano.Transaction.Trace
import RegScript.Nano.Hashing.HashWorkspace
import RegScript.Nano.Hashing.NodeHash
import RegScript.Nano.Hashing.DoubleHashSource
import RegScript.Nano.Mounted.Depth

set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe ControlBranch OperandFrame WalkHashOps TapeWalk TapeRefinement ReleaseMachine

private abbrev cs := RawSpend.cells

private theorem bindLive {x : Option α} {y : Option β} {a : α → Option γ} {b : β → Option δ}
    (first : Option.Rel p x y) (next : ∀ u v,y=some v → p u v → Option.Rel q (a u) (b v)) : Option.Rel q (x.bind a) (y.bind b) := by
  cases first with | none => exact .none | some good => exact next _ _ rfl good

private theorem hashRetains (s : PresentedFrame.Shape) (extra : Nat) {f g : Frame (M s extra)}
    (paid : MeterViews.Stable s 64 cs (PresentedExecution.workspace extra) f g) : (hashArea s extra).get g=(hashArea s extra).get f := by
  let w := PresentedExecution.workspace extra
  have ledger : before (PresentedWalk.counters s 64 cs w) (hashArea s extra) := fun j => hashStore s extra ((StoreFrame.counters 64 cs).pin j)
  have scratch := hashOutside s extra _ (before_symm _ _ (PresentedWalk.extension_meter s 64 cs w))
  exact MeterViews.view paid _ (before_symm _ _ ledger) (before_symm _ _ scratch)

private theorem noneLeft {α β : Type} {r : α → β → Prop} {a : Option α} (h : Option.Rel r a (none : Option β)) : a=none := by cases h;rfl

private theorem doubleRoute (s : PresentedFrame.Shape) (extra : Nat) (ops : Handlers (M s extra))
    (h : UInt8) (pc : Nat) (f : Frame (M s extra)) (header : h.toNat/16=11)
    (read : octet f ((ports s extra).bytes (pc+1))=14) (sel : UInt8) (take : octet f ((ports s extra).bytes (pc+2))=sel) :
    let p := PresentedExecution.ports s cs extra
    let w := hashArea s extra
    let r := (data w).inside node
    let code := PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra) (by decide) (PresentedExecution.handlers s cs extra ops)
    eval (code.policy h 14 pc 3) f =
      (eval (WalkValue.source p.store r (by decide) p.fee sel.toNat (.action .skip)) f).bind (fun g =>
        eval (.word (rowSize r.pin) 520 (fun n => (hashCharge s extra (VM.policyHashWork 14 n) 2 (Compute.blocks n+1)).seq
          ((hash w 32 n (rowByte node)).seq ((hash w 32 32 (rowByte node)).seq
            (WalkValue.write p.store r (by decide) (h.toNat%16)))))) g) := by
  dsimp only
  have arith : ¬WalkArithmetic.handles 14 := by decide
  have rows : WalkOrdinary.decode 14=none := by decide
  simp only [PresentedWalk.arms,show (14:UInt8).toNat=14 from rfl,if_neg arith,if_neg (by decide : ¬(0x2c≤14 ∧ 14≤0x2e)),
    rows,if_neg (by decide : ¬(22≤14 ∧ 14≤26)),PresentedExecution.handlers,WalkHashOps.plan,header]
  erw [TapeInvocation.selectWord _ 255 14 _ f (congrArg UInt8.toNat read) (by decide)]
  simp only [doubleHash]
  erw [TapeInvocation.selectWord _ 255 sel.toNat _ f (congrArg UInt8.toNat take) (by have := sel.toNat_lt;omega)]
  exact WalkValue.source_bind .. 

theorem doubleHashAtom (i : Input s extra) (regions : BorrowedRegions i) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (sha : host.context.sha256=Hash.sha256) (h sel : UInt8) (pc len w ifs offset : Nat)
    (family : h.toNat/16=11) (pos : Positioned (ports s extra) origin pc len os f)
    (tok : reader i pc len refs.length=.atom w (.ordinary h [14,sel])) :
    Option.Rel (holds i refs os) (eval (atom (ports s extra) (PresentedWalk.arms s 64 cs (PresentedExecution.workspace extra)
      (by decide) (PresentedExecution.handlers s cs extra ops)) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h [14,sel] st) := by
  let area := hashArea s extra
  let row := (data area).inside node
  let state := MountedSeed.store s extra
  let start := {st with code:=[]}
  have begun := framedCode i refs os f st old []
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head : octet f ((ports s extra).bytes pc)=h := by simpa using wire 0 (by simp)
  have k : octet f ((ports s extra).bytes (pc+1))=14 := wire 1 (by simp)
  have tag : octet f ((ports s extra).bytes (pc+2))=sel := wire 2 (by simp)
  rw [TapeBytes.policy _ _ _ _ _ _ _ _ f h 14 head k family (.inl (by decide)),show w=3 from size,
    doubleRoute s extra ops h pc f family k sel tag,doubleSource host sha os offset h sel st old.1.fits family]
  have choose := hashOperand i regions ((Product.left Data WalkSha.width).inside node) refs os f start sel begun pos
  have aligned : (area.inside ((Product.left Data WalkSha.width).inside node))=row := (Layout.inside_assoc ..).symm
  rw [show (hashArea s extra).inside ((Product.left Data WalkSha.width).inside node)=row from aligned] at choose
  apply bindLive choose
  rintro g ⟨x,t⟩ got ⟨selected,held,_⟩
  have fit := (sourceResult start old.1.fits os.head? sel x t got).1
  rw [TapeInvocation.selectWord _ 520 x.length _ g ((value_length row g).trans (congrArg List.length selected)) fit,eval]
  let fee := VM.policyHashWork 14 x.length
  have bounded : fee<2^32 := by dsimp [fee,VM.policyHashWork];omega
  let next := hashPaid t fee 2 (hashBlocks x)
  have paid := hashCharge_eq i regions.meter refs os g t held fee 2 (hashBlocks x) bounded
  by_cases ok : fee≤t.remaining
  · rw [if_pos ok] at paid
    rw [if_pos ok]
    have link {a : Option (Frame (M s extra))} (b : Frame (M s extra) → Option (Frame (M s extra)))
        (rel : Option.Rel (fun z t => holds i refs os z t ∧ MeterViews.Stable s 64 cs (PresentedExecution.workspace extra) g z) a (some next))
        (done_ : ∀ z,holds i refs os z next → MeterViews.Stable s 64 cs (PresentedExecution.workspace extra) g z →
          Option.Rel (holds i refs os) (b z) ((ReleaseMachine.write (h.toNat%16) (doubleValue x) next).map Prod.snd)) :
        Option.Rel (holds i refs os) (a.bind b) ((ReleaseMachine.write (h.toNat%16) (doubleValue x) next).map Prod.snd) := by
      cases rel with | some pair => exact done_ _ pair.1 pair.2
    apply link _ paid
    intro z charge fixed
    have same := hashRetains s extra fixed
    have input : valueOf row z=x := by
      change BankProgram.decodeRow 520 (node.get ((Product.left Data WalkSha.width).get (area.get z)))=_
      rw [show area.get z=area.get g from same];exact selected
    obtain ⟨out,run_,digest,keep⟩ := doubleNode area z x input fit (WalkValue.write state row (by decide) (h.toNat%16))
    change Option.Rel _ (eval ((hash area 32 x.length (rowByte node)).seq ((hash area 32 32 (rowByte node)).seq (WalkValue.write state row (by decide) (h.toNat%16)))) z) _
    rw [run_]
    have away : before row state := before_symm _ _ (outside_embedding _ node _ (outside_embedding area _ state (hashStore s extra)))
    exact writeRow i refs os out next row away (hashState i regions refs os z out next charge keep) _ (doubleValue x) digest
      (by simp [doubleValue]) regions.store
  · rw [if_neg ok] at paid
    rw [if_neg ok]
    erw [noneLeft paid];exact .none

end RegScript.NanoBase.MountedTrace
