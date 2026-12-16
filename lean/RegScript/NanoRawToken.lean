import RegScript.NanoCompiledScan
import RegScript.NanoPolicyShape
import RegScript.NanoSpecialWidth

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
  if 42≤v ∧ v≤46 then
    fixed (1+len) (if v≤43 then 1 else if v=44 then 2 else 3) k
  else if header != 176 && Wire.CPolicyFrame.requiresZero kind then k .marker
  else PolicyShape.body p len (Wire.CPolicyFrame.format kind).toNat k

private theorem regular_eq (p : BytePins n) (header kind : UInt8) (bs : Bytes) (k : Shape → Body n) (f : Frame n)
    (enc : Encoded p f bs) : run (regular p bs.length header kind k) f =
      (ReleaseControl.policy header kind bs).bind (fun w => run (k (observe w)) f) := by
  simp only [regular,ReleaseControl.policy,Bool.and_eq_true,decide_eq_true_eq]
  by_cases extra : 42≤kind.toNat ∧ kind.toNat≤46
  · rw [if_pos extra,if_pos extra]
    simpa only [List.length_cons,Nat.add_comm 1 bs.length] using fixed_eq (kind::bs) _ k f
  · simp only [if_neg extra,Wire.CPolicyFrame.frame_eq,Bool.and_eq_true]
    split <;> first | rfl | exact PolicyShape.body_eq _ _ _ _ _ _ enc

private def policy (p : Ports n) (args : BytePins n) (len loops : Nat) (header kind : UInt8)
    (batch : (Nat → Body n) → Body n) (k : Shape → Body n) : Body n :=
  let v := kind.toNat
  let dst := header.toNat%16
  if ReleaseControl.retired v then (if 22 ≤ v then k .marker else .reject)
  else if v=62 then
    if dst=0 ∧ loops<RoutineDepth.repeatLimit then .branch p.mode .reject (batch (fun w => k (.atom w)))
    else .reject
  else if v=63 then
    if dst=0 then .branch p.mode .reject (SpecialWidth.call args p.zero p.routines len (fun w => k (.atom w)))
    else .reject
  else if 64≤v ∧ v≤166 then SpecialWidth.bank args dst v len (fun w => k (.atom w))
  else if v=27 then .branch p.mode .reject (regular args len header kind k)
  else regular args len header kind k

private theorem policy_eq (p : Ports n) (args : BytePins n) (header kind : UInt8) (bs : Bytes) (k : Shape → Body n)
    (f : Frame n) (enc : Encoded args f bs) (d : Directory) (mode : Bool) (loops : Nat) (fam : header.toNat/16=11)
    (modeEq : f p.mode=mode) (zero : f p.zero=false) (dir : ∀ i, f (p.routines i)=(min d.routines.length (2^32)).testBit i.val)
    (batch : (Nat → Body n) → Body n)
    (batchEq : ∀ next, run (batch next) f = (ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) bs).bind
      (fun q => run (next (2+(bs.length-q.2.length))) f)) :
    run (policy p args bs.length loops header kind batch k) f =
      (ReleaseControl.frame d mode loops header (kind::bs)).bind (fun x => run (k (shape (kind::bs) x)) f) := by
  simp only [policy,ReleaseControl.frame,fam,bne_self_eq_false,Bool.false_eq_true,if_false,
    decide_eq_true_eq,Bool.and_eq_true,bind,pure]
  by_cases invalid : ReleaseControl.retired kind.toNat = true
  · by_cases marker : 22 ≤ kind.toNat <;> simp [invalid,marker,run,shape,observe]
  rw [if_neg invalid,if_neg invalid]
  by_cases isBatch : kind.toNat=62
  · simp only [isBatch,if_true]
    by_cases permitted : header.toNat%16=0 ∧ loops<RoutineDepth.repeatLimit
    · cases mode with
      | true => simp [permitted.1,permitted.2,guard,failure,run,modeEq]
      | false =>
        cases br : ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) bs with
        | none => simp [permitted.1,permitted.2,guard,run,modeEq,batchEq,br]
        | some q =>
          have le := (ReleaseBatch.read_suffix br).length_le
          simp [permitted.1,permitted.2,guard,run,modeEq,batchEq,br,shape,
            show 1+(bs.length+1-q.2.length)=2+(bs.length-q.2.length) by omega]
    · cases mode <;> simp [permitted,guard,failure,run]
  simp only [isBatch,if_false]
  by_cases isCall : kind.toNat=63
  · simp only [isCall,if_true]
    by_cases dst : header.toNat%16=0
    · cases mode with
      | true => simp [dst,modeEq,run,guard,failure]
      | false =>
        cases u : ReleaseBatch.u32 bs with
        | none => simp [dst,modeEq,run,guard,SpecialWidth.call_eq _ _ _ _ _ _ _ enc zero dir,u]
        | some q =>
          have le := (ReleaseBatch.u32_suffix u).length_le
          by_cases ok : q.1<d.routines.length <;> simp [dst,modeEq,run,guard,SpecialWidth.call_eq _ _ _ _ _ _ _ enc zero dir,u,
            ok,shape,failure,show 1+(bs.length+1-q.2.length)=2+(bs.length-q.2.length) by omega]
    · simp [dst,guard,failure,run]
  simp only [isCall,if_false]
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
  by_cases sig : kind.toNat=27
  · cases mode <;> simp [sig,modeEq,run,regular_eq _ _ _ _ _ _ enc,shape,Option.bind_assoc]
  · simp [sig,regular_eq _ _ _ _ _ _ enc,shape,Option.bind_assoc]

private def contextual (p : Ports n) (len loops : Nat) (batch : (Nat → Body n) → Body n) (k : Shape → Body n) : Body n :=
  select (byteBits (p.bytes 0)) 0 fun h =>
    if h=80 then loopBody (offset p.bytes 1) len k else if len=0 then .reject else
    select (byteBits (p.bytes 1)) 0 fun kind =>
      policy p (offset p.bytes 2) (len-1) loops h.toUInt8 kind.toUInt8 batch k

def body (p : Ports n) (len loops : Nat) (batch : (Nat → Body n) → Body n) (k : Shape → Body n) :=
  CompiledScan.HeaderChoice.body len p.bytes .reject (k .marker) (fun w => k (.atom (1+min w len))) (contextual p len loops batch k)

theorem body_eq (p : Ports n) (h : UInt8) (tail : Bytes) (loops : Nat) (k : Shape → Body n)
    (d : Directory) (mode : Bool) (f : Frame n) (enc : Encoded p.bytes f (h::tail))
    (modeEq : f p.mode=mode) (zero : f p.zero=false) (dir : ∀ i, f (p.routines i)=(min d.routines.length (2^32)).testBit i.val)
    (batch : (Nat → Body n) → Body n)
    (batchEq : ∀ next, run (batch next) f = (ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) (tail.drop 1)).bind
      (fun q => run (next (2+((tail.drop 1).length-q.2.length))) f)) :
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
    by_cases repeatOp : h=80
    · subst h; exact loop_eq _ _ _ _ t d mode loops
    · have ne : h.toNat≠80 := by simpa [←UInt8.toNat_inj] using repeatOp
      have fam := src.resolve_left repeatOp
      rw [if_neg ne]
      cases tail with
      | nil => simp [ReleaseControl.frame,fam,run]
      | cons kind rest =>
        have bounds : Encoded (offset p.bytes 2) f rest := offset_eq p.bytes f (h::kind::rest) enc 2
        rw [if_neg (by simp),select_byte _ _ kind (enc 1 (by simp))]
        simpa only [List.length_cons,Nat.add_sub_cancel,UInt8.ofNat_toNat] using
          policy_eq p _ h kind rest k f bounds d mode loops fam modeEq zero dir batch batchEq

end RegScript.NanoBase.RawToken
