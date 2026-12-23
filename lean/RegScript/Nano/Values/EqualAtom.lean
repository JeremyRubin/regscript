import RegScript.Nano.Values.EqualLiteral

set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace RegScript.NanoBase.WalkEqual
open OperandFrame MountedTrace CandidateProbe PresentedExecution ControlBranch TapeRefinement TapeWalk MeterViews
private abbrev cs := RawSpend.cells

private theorem stepBind {a : Option α} {b : Option β} {P : α → β → Prop} {Q : γ → δ → Prop}
    (prev : Option.Rel P a b) {next : α → Option γ} {after_ : β → Option δ}
    (step : ∀ x y,a=some x → b=some y → P x y → Option.Rel Q (next x) (after_ y)) :
    Option.Rel Q (a.bind next) (b.bind after_) := by
  cases prev with | none => exact .none | some h => exact step _ _ rfl rfl h

private theorem byteWord (pins : Fin 8 → Fin m) (x : UInt8) (k : Nat → Plan m) (f : Frame m)
    (got : octet f pins=x) : eval (.word pins 255 k) f=eval (k x.toNat) f :=
  TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat got) (by have := x.toNat_lt;omega)

private theorem byteOn (src : Layout n m) (f g : Frame m) (k : Fin 8 → Fin n) (same : src.get g=src.get f) :
    octet g (fun j => src.pin (k j))=octet f (fun j => src.pin (k j)) := by
  change (⟨bits (fun j => src.get g (k j))⟩ : UInt8)=⟨bits (fun j => src.get f (k j))⟩
  rw [same]

private theorem preserved (s : PresentedFrame.Shape) (extra : Nat) (f g bill : Frame (M s extra))
    (which : Bool) (r : Layout n (M s extra)) (stable : Stable s 64 cs (workspace extra) f bill)
    (keep : ∀ j,(row s extra which).localPin j=none → g j=bill j)
    (separate : before r (row s extra which))
    (ledger : before r (PresentedWalk.counters s 64 cs (workspace extra)))
    (work : before r (PresentedWalk.meter s 64 cs (workspace extra))) : r.get g=r.get f :=
  (funext (fun j => keep _ (separate j))).trans (view stable r ledger work)

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.cap PresentedScan.size StoreFrame.size MeteredCall.Size RawSpend.cells
  ControlBranch.eval WalkValue.source ReleaseMachine.source WalkEqual.plan WalkEqual.finish

/-- Execute the installed VERIFY_EQUAL arm from physical header and
operand bytes. Both forms include their complete source and work debits. -/
theorem atomStep (i : Input s extra) (ops : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (host : ReleaseMachine.Host) (h : UInt8) (r : Right) (pc len w ifs offset : Nat)
    (pos : Positioned (MountedTrace.ports s extra) origin pc len os f)
    (family : h.toNat/16=12) (tok : reader i pc len refs.length=.atom w (.ordinary h r.wire))
    (safe : BorrowedSafe i)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (PresentedWalk.arithmetic s 64 cs (workspace extra))) :
    Option.Rel (holds i refs os)
      (eval (atom (MountedTrace.ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) ops) defs call pc w refs ifs) f)
      (ReleaseMachine.ordinary host os offset h r.wire st) := by
  let ws := workspace extra
  let state := MountedSeed.store s extra
  let src := MountedSeed.scan s extra
  let fee := fun n => PresentedWalk.cost s 64 cs ws n 0
  let tape := MountedTrace.ports s extra
  let left := row s extra false
  let right := row s extra true
  let initial := {st with code:=r.wire}
  let tag := (h.toNat%16).toUInt8
  have tagNat : tag.toNat=h.toNat%16 := UInt8.toNat_ofNat_of_lt' (by change h.toNat%16<256;omega)
  obtain ⟨size,wire⟩ := ordinaryPins i refs os f st old tok
  have head_ : octet f (tape.bytes pc)=h := by
    have first := wire 0 (by simp)
    rw [Nat.add_zero,List.getElem_cons_zero] at first
    exact first
  rw [TapeBytes.ordinary _ _ _ _ _ _ _ _ f h head_ (by omega)]
  have route : (PresentedWalk.arms s 64 cs ws (by decide) ops).ordinary h pc w=
      plan state (by decide) src (PresentedWalk.wire s) left right fee (h.toNat%16) pc w := by
    simp only [PresentedWalk.arms,family,if_true,state,src,left,right,row,fee,Bool.false_eq_true,if_false,ws]
  rw [route,size,sourceFrame host os offset h r st family old.1.fits,plan,WalkValue.source_bind,←tagNat,show tag.toNat.toUInt8=tag from UInt8.ofNat_toNat]
  have capture (which : Bool) (g : Frame (M s extra)) (t : ReleaseMachine.State)
      (start : holds i refs os g t) (place : Positioned tape origin pc len os g) (sel : UInt8) :=
    operand i (row s extra which) refs os g t sel start place safe (storeRow s extra which)
      (rowOutside which (PresentedWalk.scanned_arithmetic s 64 cs ws))
      (fun j => rowOutside which (PresentedWalk.extension_arithmetic s 64 cs ws) ((Product.right _ extra).pin j))
      (fun j n b => rowOutside which (PresentedWalk.controlField_arithmetic s 64 cs ws j n b))
      (fun slot active => rowOutside which (borrow slot active))
  have answer (g : Frame (M s extra)) (t : ReleaseMachine.State) (held : holds i refs os g t)
      (x y : Bytes) (lx : valueOf left g=x) (ry : valueOf right g=y) (bx : x.length≤520) (by_ : y.length≤520) :=
    equalCharge i refs os g t held safe left right x y lx ry bx by_ (by
      intro rr member
      rcases List.mem_cons.mp member with left_|other
      · rw [left_];exact rowMeter s extra false
      · rw [List.mem_singleton.mp other];exact rowMeter s extra true)
  apply stepBind (capture false f initial (framedCode i refs os f st old r.wire) pos tag)
  rintro g ⟨x,t⟩ _ got ⟨lv,held,bill,fixed,keep⟩
  have bound := (sourceResult initial old.1.fits os.head? tag x t got).1
  have position := operandPosition s extra left f bill g pos fixed keep (storeRow s extra false)
    (fun j n b => rowOutside false (PresentedWalk.controlField_arithmetic s 64 cs ws j n b))
  have scanned : src.get g=src.get f := by
    have off : before src left := rowOutside false (PresentedWalk.scanned_arithmetic s 64 cs ws)
    have same : src.get g=src.get bill := funext fun j => keep (src.pin j) (off j)
    exact same.trans (MeterViews.scanned fixed)
  have tapeByte (n : Nat) : octet g (tape.bytes n)=octet f (tape.bytes n) := by
    dsimp only [tape,MountedTrace.ports,PresentedWalk.pins]
    exact byteOn src f g (PresentedWalk.wire s n) scanned
  let pins := fun n j => src.pin (PresentedWalk.wire s n j)
  have atPins (n : Nat) (b : UInt8) (haveByte : octet g (tape.bytes n)=b) : octet g (pins n)=b := by
    simpa only [tape,MountedTrace.ports,PresentedWalk.pins,src,MountedSeed.scan,pins] using haveByte
  cases r with
  | selected sel legal =>
    have encoded : octet g (tape.bytes (pc+1))=sel := (tapeByte _).trans (wire 1 (by simp [ReleaseEqualFields.Right.wire]))
    rw [byteWord (pins (pc+1)) sel _ _ (atPins _ _ encoded)]
    have low : sel.toNat≠255 := by omega
    have scalar : ¬sel.toNat ≥ 128 := by omega
    simp only [low,scalar,if_false,ReleaseEqualFields.Right.wire,List.length_cons,List.length_nil,if_true,Right.read]
    rw [WalkValue.source_bind]
    apply stepBind (capture true g {t with code:=[]} (framedCode i refs os g t held []) position sel)
    rintro z ⟨y,u⟩ _ selected ⟨rv,final,bill2,stable2,keep2⟩
    have leftValue := preserved s extra g z bill2 true left stable2 keep2 (separateRows s extra)
      (rowMeter s extra false).1 (rowMeter s extra false).2
    exact answer z u final x y ((congrArg (BankProgram.decodeRow 520) leftValue).trans lv) rv bound
      (sourceResult {t with code:=[]} held.1.fits os.head? sel y u selected).1
  | literal n ys width =>
    have fit : ys.length≤520 := by have := n.toNat_lt;omega
    let z := right.put g (BankProgram.encodeValue 520 ys)
    have rb : valueOf right z=ys := by
      change BankProgram.decodeRow 520 (right.get (right.put g _))=_
      rw [Layout.get_put];exact BankProgram.decode_encode 520 ys fit fit
    have leftValue : left.get z=left.get g := funext fun j => by
      have disjoint : right.localPin (left.pin j)=none := separateRows s extra j
      simp only [z,Layout.get,Layout.put,disjoint]
    have ready := answer z {t with code:=[]} (putRow i refs os g _ (framedCode i refs os g t held []) true (BankProgram.encodeValue 520 ys) borrow) x ys
      ((congrArg (BankProgram.decodeRow 520) leftValue).trans lv) rb bound fit
    by_cases short : n.toNat < 127
    · let tagByte := (128 + n.toNat).toUInt8
      have cast : tagByte.toNat = 128 + n.toNat :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
      have marker : octet g (tape.bytes (pc+1))=tagByte :=
        (tapeByte _).trans ((wire 1 (by simp [ReleaseEqualFields.Right.wire,short])).trans (by simp [ReleaseEqualFields.Right.wire,short,tagByte]))
      have wireBytes (j) (inside : j<ys.length) : octet (src.get g) (PresentedWalk.wire s (pc+2+j))=ys[j] := by
        have raw := wire (j+2) (by simp [ReleaseEqualFields.Right.wire,short];omega)
        have v : octet f (tape.bytes (pc+(j+2)))=ys[j] := raw.trans (by simp [ReleaseEqualFields.Right.wire,short])
        have seen := atPins (pc+(j+2)) _ ((tapeByte _).trans v)
        rw [show pc+2+j=pc+(j+2) by omega]
        change (⟨bits (fun b => g (pins (pc+(j+2)) b))⟩ : UInt8)=_
        exact seen
      rw [byteWord (pins (pc+1)) tagByte _ _ (atPins _ _ marker),cast,
        if_neg (by omega : 128+n.toNat ≠ 255),if_pos (by omega : 128+n.toNat ≥ 128),
        show 128+n.toNat-128=n.toNat by omega]
      have full : 2+n.toNat=1+(ReleaseEqualFields.Right.literal n ys width).wire.length := by simp [ReleaseEqualFields.Right.wire,short];omega
      rw [if_pos full,←width]
      simp only [Right.read,Option.bind_some]
      simp only [eval]
      rw [loadLiteral src (PresentedWalk.wire s) right g _ ys fit (rowOutside true (PresentedWalk.scanned_arithmetic s 64 cs ws)) wireBytes,Option.bind_some]
      exact ready
    · have marker : octet g (tape.bytes (pc+1))=255 :=
        (tapeByte _).trans ((wire 1 (by simp [ReleaseEqualFields.Right.wire,short])).trans
          (by simp [ReleaseEqualFields.Right.wire,short]))
      have count : octet g (tape.bytes (pc+2))=n :=
        (tapeByte _).trans ((wire 2 (by simp [ReleaseEqualFields.Right.wire,short])).trans
          (by simp [ReleaseEqualFields.Right.wire,short]))
      have wireBytes (j) (inside : j<ys.length) : octet (src.get g) (PresentedWalk.wire s (pc+3+j))=ys[j] := by
        have raw := wire (j+3) (by simp [ReleaseEqualFields.Right.wire,short];omega)
        have v : octet f (tape.bytes (pc+(j+3)))=ys[j] := raw.trans (by simp [ReleaseEqualFields.Right.wire,short])
        have seen := atPins (pc+(j+3)) _ ((tapeByte _).trans v)
        rw [show pc+3+j=pc+(j+3) by omega]
        change (⟨bits (fun b => g (pins (pc+(j+3)) b))⟩ : UInt8)=_
        exact seen
      rw [byteWord (pins (pc+1)) 255 _ _ (atPins _ _ marker)]
      have ff : (255 : UInt8).toNat=255 := by decide
      have long : ¬(1+(ReleaseEqualFields.Right.literal n ys width).wire.length<3) := by simp [ReleaseEqualFields.Right.wire,short];omega
      have full : 3+n.toNat=1+(ReleaseEqualFields.Right.literal n ys width).wire.length := by simp [ReleaseEqualFields.Right.wire,short];omega
      rw [ff,if_pos rfl,if_neg long,byteWord (pins (pc+2)) n _ _ (atPins _ _ count),if_pos full,←width]
      simp only [Right.read,Option.bind_some]
      simp only [eval]
      rw [loadLiteral src (PresentedWalk.wire s) right g _ ys fit (rowOutside true (PresentedWalk.scanned_arithmetic s 64 cs ws)) wireBytes,Option.bind_some]
      exact ready

end RegScript.NanoBase.WalkEqual
