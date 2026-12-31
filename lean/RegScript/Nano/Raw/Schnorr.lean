import RegScript.Nano.Hashing.SchnorrCheck
import RegScript.Nano.Curve.Route

set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option allowUnsafeReducibility true
namespace RegScript.NanoBase.RawSpend
open TransactionFields MountedTrace OperandFrame CandidateProbe ControlBranch TapeWalk TapeRefinement

attribute [local irreducible] PresentedScan.cap PresentedScan.size MeteredCall.Size StoreFrame.size RawSpend.cells

private theorem readByteSource (p : WalkPayload.Ports n m bs cs) (row : Layout Width m) (short : 8≤bs)
    (pins : BytePins m) (sel : UInt8) (next : Plan m) (f : Frame m) (read : octet f pins=sel) :
    eval (.word pins 255 (fun v => WalkValue.source p.store row short (fun n => p.fee n) v next)) f=
      (eval (WalkValue.source p.store row short p.fee sel.toNat (.action .skip)) f).bind (eval next) := by
  rw [WalkCurve.byteWord _ _ _ _ _ read,if_pos (by have := sel.toNat_lt;omega),WalkValue.source_bind]
  rw [WalkValue.source,WalkValue.route_eq,WalkValue.source,WalkValue.route_eq]
  rfl

/-- BIP340SCHNORRVERIFY in the public interpreter follows the three selectors
on authenticated wires. All domains, alias combinations and verdicts
are related to the release state, including charged bank operands. -/
theorem schnorrAtom (s : PresentedFrame.Shape) (tx : Host.Tx) (idx : UInt32) (refs os)
    (i : Input s (TransactionArm.extra (shape tx))) (ctx : i.context=Context tx idx)
    (f : Frame (TransactionArm.M (shape tx) s)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (real : ∀ d pk sig msg,host.schnorr d pk sig msg=some (VM.Schnorr.verify Hash.sha256 d pk sig msg))
    (h a b c : UInt8) (pc len count depth offset : Nat) (defs : Bool) (call : Call (TransactionArm.M (shape tx) s))
    (fam : h.toNat/16=11) (token : reader i pc len refs.length=.atom count (.ordinary h [36,a,b,c]))
    (pos : Positioned (ports s (TransactionArm.extra (shape tx))) base pc len os f)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.extension s 64 cells (TransactionArm.span (shape tx))) ∧
      before slot (MountedSeed.store s (TransactionArm.extra (shape tx)))) (safe : BorrowedSafe i) :
    let t := shape tx
    let extra := TransactionArm.extra t
    let arm := PresentedWalk.arms s 64 cells (TransactionArm.span t) (by decide) (PresentedExecution.handlers s cells extra (handlers t s))
    Option.Rel (holds i refs os) (eval (atom (ports s extra) arm defs call pc count refs depth) f)
      (ReleaseMachine.ordinary host os offset h [36,a,b,c] st) := by
  dsimp only
  let t := shape tx;let extra := TransactionArm.extra t;let p := TransactionArm.ports t s
  let code := (ports s extra).bytes;let row := curveRow t s
  let verify := WalkCurve.selected p.store (curveState t s) (by decide) p.fee (h.toNat%16)
  let read := fun (id : Fin 3) (off : Nat) (next : Plan _) => Plan.word (code (pc+off)) 255 (fun sel => WalkValue.source p.store (row id) (by decide) (fun n => p.fee n) sel next)
  obtain ⟨width,wire⟩ := ordinaryPins i refs os f st old token
  have head_ : octet f (code pc)=h := wire 0 (by simp)
  have kind : octet f (code (pc+1))=36 := wire 1 (by simp)
  have first : octet f (code (pc+2))=a := wire 2 (by simp)
  have second : octet f (code (pc+3))=b := wire 3 (by simp)
  have third : octet f (code (pc+4))=c := wire 4 (by simp)
  have byte (g : Frame (TransactionArm.M t s)) (off : Nat) (same : p.source.get g=p.source.get f) :
      octet g (code (pc+off))=octet f (code (pc+off)) := by
    have at_ (x : Frame (TransactionArm.M t s)) : octet (p.source.get x) (p.code (pc+off))=octet x (code (pc+off)) := TransactionArm.scanByte s cells extra (pc+off) x
    exact (at_ g).symm.trans ((congrArg (fun v => octet v (p.code (pc+off))) same).trans (at_ f))
  have load (g : Frame (TransactionArm.M t s)) (id : Fin 3) (off : Nat) (next : Plan _) (sel : UInt8)
      (is_ : octet g (code (pc+off))=sel) := readByteSource p (row id) (by decide) _ sel next g is_
  have capture (g : Frame (TransactionArm.M t s)) (state : ReleaseMachine.State) (id : Fin 3)
      (have_ : holds i refs os g state) (here : Positioned (ports s extra) base pc len os g) (sel : UInt8) :=
    curveRead s tx idx refs os i ctx id g state have_ here sel safe (fun slot ok => (borrow slot ok).1)
  rw [rawSchnorrRoute s t defs call pc count refs depth f h fam head_ kind,
    curveRoute t s h pc count f fam kind,show count=5 from width,if_pos rfl,
    WalkCurve.rawSchnorrSource _ _ _ _ _ _ _ _ fam old.1.fits]
  change Option.Rel _ (eval (read 0 2 (read 1 3 (read 2 4 verify))) f) _
  rw [show eval (read 0 2 (read 1 3 (read 2 4 verify))) f=_ from load f 0 2 _ a first]
  apply thenStep (capture f {st with code:=[b,c]} 0 (framedCode _ _ _ _ _ old _) pos a)
  rintro g ⟨pk,v⟩ _ _ ⟨vx,active,here,data,_⟩
  have bget := (byte g 3 data).trans second
  change Option.Rel _ (eval (read 1 3 (read 2 4 verify)) g) _
  rw [show eval (read 1 3 (read 2 4 verify)) g=_ from load g 1 3 _ b bget]
  apply thenStep (capture g {v with code:=[c]} 1 (framedCode _ _ _ _ _ active _) here b)
  rintro g' ⟨sig,v'⟩ _ _ ⟨vy,active',here',data',prior⟩
  have cget := (byte g' 4 (data'.trans data)).trans third
  change Option.Rel _ (eval (read 2 4 verify) g') _
  rw [show eval (read 2 4 verify) g'=_ from load g' 2 4 _ c cget]
  apply thenStep (capture g' {v' with code:=[]} 2 (framedCode _ _ _ _ _ active' _) here' c)
  rintro z ⟨msg,u⟩ _ found ⟨vz,last,_,_,keep⟩
  have codeEmpty : u.code = [] := congrArg ReleaseMachine.State.code
    (sourceResult {v' with code:=[]} active'.1.fits _ _ _ _ found).2
  exact checkCurve s tx idx refs os i ctx z u last host real codeEmpty (h.toNat%16) pk sig msg
    ((congrArg (BankProgram.decodeRow 520) ((keep 0 (by decide)).trans (prior 0 (by decide)))).trans vx)
    ((congrArg (BankProgram.decodeRow 520) (keep 1 (by decide))).trans vy) vz borrow safe

end RegScript.NanoBase.RawSpend
