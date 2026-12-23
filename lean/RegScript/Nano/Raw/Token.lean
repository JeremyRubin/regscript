import RegScript.CSource.Header.EffectScan
import RegScript.Nano.Program.CompiledScan
import RegScript.Nano.Program.ConstantShape
import RegScript.Nano.Program.SliceShape
import RegScript.Nano.Program.SpecialWidth

namespace RegScript.NanoBase.RawToken
open ReleaseControl UlebSelect PolicyShape


structure Ports (n : Nat) where
  bytes : BytePins n
  mode : Fin n
  zero : Fin n
  routines : Fin 35 → Fin n

def shape (tail : Bytes) : ReleaseControl.Frame → Shape
  | .ordinary f => observe f
  | .special _ rest => .atom (1+(tail.length-rest.length))

private def loopBody (p : BytePins n) (len : Nat) (k : Shape → Body n) : Body n :=
  if len<2 then .reject else select (byteBits (p 1)) 0 fun size =>
    if 2+size≤len then k (.loop size) else .reject

private theorem loop_eq (p : BytePins n) (bs : Bytes) (k : Shape → Body n) (f : Frame n) (enc : Encoded p f bs)
    (d : Directory) (mode : Bool) (loops : Nat) :
    run (loopBody p bs.length k) f = (ReleaseControl.frame d mode loops 80 bs).bind (fun t => run (k (shape bs t)) f) := by
  rcases bs with _ | ⟨last,_ | ⟨sz,body⟩⟩
  · rfl
  · rfl
  · rw [loopBody,if_neg (by simp),select_byte _ _ sz (enc 1 (by simp))]
    change run (if 2+sz.toNat≤body.length+1+1 then k (.loop sz.toNat) else .reject) f =
      (((Wire.span sz.toNat body).bind (fun x => some (Wire.Frame.loop last x.1 x.2))).bind
        (fun w => some (ReleaseControl.Frame.ordinary w))).bind _
    by_cases room : sz.toNat≤body.length
    · simp [Nat.min_eq_left room,Wire.span,show 2+sz.toNat≤body.length+1+1 by omega,shape,observe]
    · simp [Wire.span,show min sz.toNat body.length≠sz.toNat by omega,
        show ¬2+sz.toNat≤body.length+1+1 by omega,run]

private def regular (p : BytePins n) (len : Nat) (header kind : UInt8) (k : Shape → Body n) : Body n :=
  let v := kind.toNat
  if let some form := ReleaseSliceFields.policyForm kind then SliceShape.body p len form k else
  if ReleaseProduct.handles kind then fixed (1+len) (ReleaseProduct.width kind) k else
  if 42≤v ∧ v≤46 then
    fixed (1+len) (if v≤43 then 1 else if v=44 then 2 else 3) k
  else if header != 176 && Wire.CPolicyFrame.requiresZero kind then k .marker
  else PolicyShape.body p len (Wire.CPolicyFrame.format kind).toNat k

private theorem regular_eq (p : BytePins n) (header kind : UInt8) (bs : Bytes) (k : Shape → Body n) (f : Frame n)
    (enc : Encoded p f bs) : run (regular p bs.length header kind k) f =
      (ReleaseControl.policy header kind bs).bind (fun w => run (k (observe w)) f) := by
  simp only [regular,ReleaseControl.policy,Bool.and_eq_true,decide_eq_true_eq]
  cases tag : ReleaseSliceFields.policyForm kind
  case some form => exact SliceShape.body_eq _ _ _ _ _ _ enc tag
  by_cases product : ReleaseProduct.handles kind
  · rw [if_pos product,if_pos product]
    simpa only [List.length_cons,Nat.add_comm 1 bs.length] using fixed_eq (kind::bs) (ReleaseProduct.width kind) k f
  rw [if_neg product,if_neg product]
  by_cases extra : 42≤kind.toNat ∧ kind.toNat≤46
  · rw [if_pos extra,if_pos extra]
    simpa only [List.length_cons,Nat.add_comm 1 bs.length] using fixed_eq (kind::bs) _ k f
  · simp only [if_neg extra,Wire.CPolicyFrame.frame_eq,Bool.and_eq_true]
    split <;> first | rfl | exact PolicyShape.body_eq _ _ _ _ _ _ enc

private def policy (args : BytePins n) (len : Nat) (header kind : UInt8)
    (k : Shape → Body n) : Body n :=
  let v := kind.toNat
  if ReleaseControl.policyMarker v then k .marker
  else if 64≤v ∧ v≤166 then SpecialWidth.bank args (header.toNat%16) v len (fun w => k (.atom w))
  else regular args len header kind k

private theorem policy_eq (args : BytePins n) (header kind : UInt8) (bs : Bytes) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded args f bs) (d : Directory) (mode : Bool) (loops : Nat) (fam : header.toNat/16=11) :
    run (policy args bs.length header kind k) f =
      (ReleaseControl.frame d mode loops header (kind::bs)).bind (fun x => run (k (shape (kind::bs) x)) f) := by
  have c : header ≠ 92 := by intro e; subst header; contradiction
  have b : header ≠ 93 := by intro e; subst header; contradiction
  have i : header ≠ 83 := by intro e; subst header; contradiction
  simp only [policy,ReleaseControl.frame,c,b,i,fam,bne_self_eq_false,Bool.false_eq_true,if_false,
    decide_eq_true_eq,Bool.and_eq_true,bind,pure]
  by_cases invalid : ReleaseControl.policyMarker kind.toNat = true
  · simp [invalid,shape,observe]
  rw [if_neg invalid,if_neg invalid]
  by_cases bank : 64≤kind.toNat ∧ kind.toNat≤166
  · rw [if_pos bank,if_pos bank,SpecialWidth.bank_eq _ _ _ _ _ _ enc,← BankFrame.read_eq header kind bs,BankFrame.read]
    cases result : run BankFrame.body (BankFrame.inputFrame header kind bs) with
    | none => rfl
    | some out =>
      let used := (BankFrame.output out).2
      have le : (bs.drop used).length≤bs.length := by simp
      simp only [Option.map_some,Option.bind_some,shape,List.length_cons]
      change run (k (.atom (2+(bs.length-(bs.drop used).length)))) f =
        run (k (.atom (1+(bs.length+1-(bs.drop used).length)))) f
      congr 3; omega
  simp only [bank,if_false]
  simp [regular_eq _ _ _ _ _ _ enc,shape,Option.bind_assoc]

/-- The policy decoder includes the kind in its operand count.
For LOADCURVE the opcode already supplies that kind. -/
private def packed (k : Shape → Body n) : Shape → Body n
  | .atom w => k (.atom (1+(w-2)))
  | other => k other

private theorem packed_eq (k : Shape → Body n) (fr : Wire.Frame) :
    packed k (observe fr) = k (observe (CSource.HeaderEffects.operands fr)) := by
  cases fr <;> simp [packed,observe,CSource.HeaderEffects.operands]
  congr 3 <;> omega

private theorem packedCurve_eq (p : BytePins n) (bs : Bytes) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded p f bs) :
    run (PolicyShape.body p bs.length 6 (packed k)) f =
      (ReleaseEffectFields.frame 35 bs).bind (fun w => run (k (observe w)) f) := by
  rw [← CSource.HeaderEffects.curve,PolicyShape.body_eq p 35 bs 6 (packed k) f enc]
  cases Wire.CPolicyFrame.framed 6 35 bs <;> simp [packed_eq]

private def contextual (p : Ports n) (len loops : Nat) (batch : (Nat → Body n) → Body n) (k : Shape → Body n) : Body n :=
  select (byteBits (p.bytes 0)) 0 fun h =>
    if h/16=2 then ConstantShape.body (offset p.bytes 1) len k
    else if h=80 then loopBody (offset p.bytes 1) len k
    else if h=85 then PolicyShape.body (offset p.bytes 1) len 6 (packed k)
    else if h=93 then
      if loops<RoutineDepth.repeatLimit then .branch p.mode .reject (batch (fun w => k (.atom w)))
      else .reject
    else if h=92 then .branch p.mode .reject
      (SpecialWidth.call (offset p.bytes 1) p.zero p.routines len (fun w => k (.atom w)))
    else if len=0 then .reject
    else if h=83 then arms 1 (offset p.bytes 2) (len-1) k
    else select (byteBits (p.bytes 1)) 0 fun kind =>
      policy (offset p.bytes 2) (len-1) h.toUInt8 kind.toUInt8 k

def body (p : Ports n) (len loops : Nat) (batch : (Nat → Body n) → Body n) (k : Shape → Body n) :=
  CompiledScan.HeaderChoice.body len p.bytes .reject (k .marker) (fun w => k (.atom (1+min w len))) (contextual p len loops batch k)

theorem body_eq (p : Ports n) (h : UInt8) (tail : Bytes) (loops : Nat) (k : Shape → Body n)
    (d : Directory) (mode : Bool) (f : Frame n) (enc : Encoded p.bytes f (h::tail))
    (modeEq : f p.mode=mode) (zero : f p.zero=false) (dir : ∀ i, f (p.routines i)=(min d.routines.length (2^32)).testBit i.val)
    (batch : (Nat → Body n) → Body n)
    (batchEq : ∀ next, run (batch next) f = (ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) tail).bind
      (fun q => run (next (1+(tail.length-q.2.length))) f)) :
    run (body p tail.length loops batch k) f =
      (ReleaseControl.frame d mode loops h tail).bind (fun x => run (k (shape tail x)) f) := by
  let next : CompiledScan.HeaderChoice.Action → Body n
    | .invalid => .reject | .marker => k .marker | .ordinary w => k (.atom (1+min w tail.length))
    | .context => contextual p tail.length loops batch k
  change run (CompiledScan.HeaderChoice.body _ _ (next .invalid) (next .marker) (fun w => next (.ordinary w)) (next .context)) _ = _
  rw [CompiledScan.HeaderChoice.run_action _ _ _ _ enc]
  have src := CompiledScan.HeaderChoice.action_source h tail d mode loops
  cases tag : CompiledScan.HeaderChoice.action h tail with
  | invalid => rw [tag] at src; rw [src]; rfl
  | marker => rw [tag] at src; rw [src]; rfl
  | ordinary w => rw [tag] at src; rw [src]; simp [next,shape,observe]
  | context =>
    rw [tag] at src
    change run (contextual p tail.length loops batch k) f = _
    rw [contextual,select_byte _ _ h (enc 0 (by simp))]
    have t : Encoded (offset p.bytes 1) f tail := offset_eq p.bytes f (h::tail) enc 1
    by_cases constant : h.toNat/16=2
    · have call : h ≠ 92 := by intro e; subst h; contradiction
      have batchNe : h ≠ 93 := by intro e; subst h; contradiction
      have cond : h ≠ 83 := by intro e; subst h; contradiction
      simp [constant,ConstantShape.body_eq _ _ _ _ t,ReleaseControl.frame,call,batchNe,cond,
        shape,Option.bind_assoc]
    rw [if_neg constant]
    rcases src with (bad|(rfl|rfl|rfl|rfl|rfl))|fam
    · contradiction
    · exact loop_eq _ _ _ _ t d mode loops
    · cases tail with
      | nil => rfl
      | cons cond sizes =>
        have bounds : Encoded (offset p.bytes 2) f sizes := offset_eq p.bytes f (83::cond::sizes) enc 2
        simp [ReleaseControl.frame,bind,pure]
        rw [arms_eq 1 _ cond sizes k f bounds]
        cases ReleaseControl.branch (cond::sizes) <;> rfl
    · change run (PolicyShape.body _ _ 6 (packed k)) f = _
      rw [packedCurve_eq _ _ _ _ t]
      cases eq : ReleaseEffectFields.frame 35 tail <;>
        simp [ReleaseControl.frame,ReleaseEffectFields.control,ReleaseEffectFields.kind,eq,shape]
    · cases mode with
      | true => simp [ReleaseControl.frame,run,modeEq,guard,failure]
      | false =>
        have sel := SpecialWidth.call_eq _ _ _ _ (fun w => k (.atom w)) f _ t zero dir
        simp [run,modeEq,sel]
        cases tail with
        | nil => rfl
        | cons id rest =>
          by_cases ok : id.toNat < d.routines.length <;>
            simp [ReleaseControl.frame,guard,ok,shape,failure]
    · by_cases room : loops < RoutineDepth.repeatLimit
      · cases mode with
        | true => simp [ReleaseControl.frame,room,guard,failure,modeEq,run]
        | false => simp [ReleaseControl.frame,room,guard,modeEq,run,batchEq,shape,Option.bind_assoc]
      · cases mode <;> simp [ReleaseControl.frame,room,guard,failure,run]
    · have c : h.toNat ≠ 92 := by omega
      have b : h.toNat ≠ 93 := by omega
      have i : h.toNat ≠ 83 := by omega
      simp only [if_neg (show h.toNat ≠ 80 by omega),if_neg (show h.toNat ≠ 85 by omega),if_neg c,if_neg b,if_neg i]
      cases tail with
      | nil =>
        have hc : h ≠ 92 := by intro e; subst h; contradiction
        have hb : h ≠ 93 := by intro e; subst h; contradiction
        have hi : h ≠ 83 := by intro e; subst h; contradiction
        simp [ReleaseControl.frame,hc,hb,hi,fam,run]
      | cons kind rest =>
        have bounds : Encoded (offset p.bytes 2) f rest := offset_eq p.bytes f (h::kind::rest) enc 2
        rw [if_neg (by simp),select_byte _ _ kind (enc 1 (by simp))]
        simpa only [List.length_cons,Nat.add_sub_cancel,UInt8.ofNat_toNat] using
          policy_eq _ h kind rest k f bounds d mode loops fam

end RegScript.NanoBase.RawToken
