import RegScript.NanoMountedSelector
import RegScript.NanoMountedEffects
import RegScript.NanoTapeCall

namespace RegScript.NanoBase.TapeBytes
open ProgramTokens ReleaseControl ControlBranch TapeWalk CandidateProbe

private def special (d : Directory) (h : UInt8) (tail : Bytes) : Atom → Prop
  | .ordinary .. => False
  | .call id => h=176 ∧ tail.head?=some 63 ∧ id<d.routines.length
  | .batch _ => h=176 ∧ tail.head?=some 62
  | .bank dst kind _ _ => h.toNat/16=11 ∧ dst=h.toNat%16 ∧ ∃ k,tail.head?=some k ∧ kind=k.toNat

private theorem policyHeader (h : UInt8) (f : h.toNat/16=11) (dst : h.toNat%16=0) : h=176 :=
  UInt8.toNat_inj.mp (by change h.toNat=176;omega)

private theorem bank (dst kind : Nat) (input : Bytes) (a : Atom) (suffix : Bytes)
    (hit : bankFrame dst kind input=some (.special a suffix)) : ∃ id age,a=.bank dst kind id age := by
  let parse (id : Nat) (bs : Bytes) : Option ReleaseControl.Frame := do
    if kind/16=4 || (kind=160 || kind = 166) then
      let age::bs := bs | none
      if age=255 then
        let (n,rest) ← ReleaseBatch.u32 bs
        return .special (.bank dst kind id (some (age,n))) rest
      return .special (.bank dst kind id (some (age,0))) bs
    return .special (.bank dst kind id none) bs
  have output (id : Nat) (bs : Bytes) (ok : parse id bs=some (.special a suffix)) :
      ∃ id age,a=.bank dst kind id age := by
    by_cases age : kind/16=4 || (kind=160 || kind = 166)
    · cases bs with
      | nil => simp [parse,age] at ok
      | cons x xs =>
        by_cases far : x=255
        · simp [parse,age,far,Option.bind_eq_some_iff] at ok
          grind
        · simp [parse,age,far] at ok;grind
    · simp [parse,age] at ok;grind
  by_cases reg : dst<15
  · by_cases ext : kind≥160
    · cases input with
      | nil => simp [bankFrame,reg,ext,guard] at hit
      | cons id bs => exact output id.toNat bs (by cases bs <;> simpa [bankFrame,parse,reg,ext,guard] using hit)
    · exact output (kind%16) input (by cases input <;> simpa [bankFrame,parse,reg,ext,guard] using hit)
  · simp [bankFrame,reg,guard,failure] at hit

private theorem specialHeader (d : Directory) (mode : Bool) (depth : Nat) (h : UInt8) (tail : Bytes) (a : Atom) (r : Bytes)
    (hit : frame d mode depth h tail=some (.special a r)) : special d h tail a := by
  unfold frame at hit
  by_cases family : h.toNat/16 != 11
  · simp [family,Option.bind_eq_some_iff] at hit
  · have fam : h.toNat/16=11 := by simpa using family
    cases tail with
    | nil => simp [family] at hit
    | cons k rest =>
      simp only [family,Bool.false_eq_true,if_false] at hit
      split at hit
      · split at hit <;> cases hit
      split at hit
      · rename_i batch
        simp [Option.bind_eq_some_iff,guard] at hit
        obtain ⟨⟨dst,_,_⟩,_,_,_,rfl,_⟩ := hit
        exact ⟨policyHeader _ fam dst,congrArg some (UInt8.toNat_inj.mp batch)⟩
      split at hit
      · rename_i call
        simp [Option.bind_eq_some_iff,guard] at hit
        obtain ⟨⟨dst,_⟩,id,_,_,bound,rfl,_⟩ := hit
        exact ⟨policyHeader _ fam dst,congrArg some (UInt8.toNat_inj.mp call),bound⟩
      split at hit
      · obtain ⟨id,age,rfl⟩ := bank _ _ _ _ _ hit
        exact ⟨fam,rfl,k,rfl,rfl⟩
      split at hit <;> first | contradiction | simp [Option.bind_eq_some_iff] at hit

/-- Recover the exact successful release frame at an ordinary token. -/
theorem ordinaryFrame (d : Directory) (mode : Bool) (bytes : Bytes) (pc len depth w : Nat) (h : UInt8) (args : Bytes)
    (hit : source d mode bytes pc len depth=.atom w (.ordinary h args)) :
    w=1+args.length ∧ ∃ tail rest,(bytes.drop pc).take len=h::tail ∧
      frame d mode depth h tail=some (.ordinary (.op args rest)) := by
  cases part : (bytes.drop pc).take len with
  | nil => simp [source,part] at hit
  | cons hdr tail =>
    simp only [source,part] at hit
    cases scan : CompiledScan.read d mode depth hdr tail with
    | none => simp [scan,token] at hit
    | some item =>
      have raw := scan
      rw [CompiledScan.read_eq,Scanner.frame_eq] at raw
      cases item with
      | special a rest =>
        simp only [scan,token,Token.atom.injEq] at hit
        obtain ⟨_,rfl⟩ := hit;exact False.elim (specialHeader _ _ _ _ _ _ _ raw)
      | ordinary wf =>
        cases wf <;> simp [scan,token] at hit
        obtain ⟨rfl,rfl,rfl⟩ := hit
        exact ⟨rfl,_,_,rfl,raw⟩

/-- Header and operand bytes of the ordinary release atom occupy the
same contiguous prefix that the physical dispatcher reads. -/
theorem ordinaryPrefix (d : Directory) (mode : Bool) (bytes : Bytes) (pc len depth w : Nat) (h : UInt8) (args : Bytes)
    (hit : source d mode bytes pc len depth=.atom w (.ordinary h args)) :
    w=1+args.length ∧ ∃ rest,(bytes.drop pc).take len=(h::args)++rest := by
  obtain ⟨size,tail,rest,part,raw⟩ := ordinaryFrame d mode bytes pc len depth w h args hit
  exact ⟨size,rest,part.trans (congrArg (List.cons _) (ReleaseControl.frame_parts _ _ _ _ _ _ raw))⟩

private theorem specialPrefix (d : Directory) (mode : Bool) (bs : Bytes) (pc len depth w : Nat) (op : Atom)
    (typed : ∀ h args, op≠.ordinary h args)
    (hit : source d mode bs pc len depth=.atom w op) :
    ∃ h tail rest,(bs.drop pc).take len=h::tail ∧ frame d mode depth h tail=some (.special op rest) ∧
      w=1+tail.length-rest.length ∧ special d h tail op := by
  cases part : (bs.drop pc).take len with
  | nil => simp [source,part] at hit
  | cons h tail =>
    simp only [source,part] at hit
    cases scan : CompiledScan.read d mode depth h tail with
    | none => simp [scan,token] at hit
    | some item =>
      have raw := scan
      rw [CompiledScan.read_eq,Scanner.frame_eq] at raw
      cases item with
      | special a rest =>
        simp only [scan,token,Token.atom.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        exact ⟨h,tail,rest,rfl,raw,rfl,specialHeader _ _ _ _ _ _ _ raw⟩
      | ordinary wf =>
        cases wf <;> simp [scan,token] at hit
        exact False.elim (typed _ _ hit.2.symm)

/-- CALL and BATCH are rejected in definitions at scan time, including
when control flow would skip the instruction during execution. -/
theorem invokeMode (d : Directory) (mode : Bool) (bs : Bytes) (pc len depth w : Nat) (op : Atom)
    (kind : (∃ id,op=.call id) ∨ ∃ batch,op=.batch batch) (hit : source d mode bs pc len depth=.atom w op) : mode=false := by
  cases mode with
  | false => rfl
  | true =>
    rcases kind with ⟨id,rfl⟩|⟨b,rfl⟩
    · obtain ⟨_,tail,_,_,raw,_,rfl,head,_⟩ := specialPrefix d true bs pc len depth w (.call id) (by intro _ _ h;cases h) hit
      cases tail with
      | nil => contradiction
      | cons k data => cases head;simp [frame,guard,failure] at raw
    · obtain ⟨_,tail,_,_,raw,_,rfl,head⟩ := specialPrefix d true bs pc len depth w (.batch b) (by intro _ _ h;cases h) hit
      cases tail with
      | nil => contradiction
      | cons k data => cases head;simp [frame,guard,failure] at raw

theorem callPrefix (d : Directory) (bs : Bytes) (pc len depth w id : Nat)
    (hit : source d false bs pc len depth=.atom w (.call id)) :
    id<d.routines.length ∧ ∃ wire,(bs.drop pc).take len=176::63::wire := by
  obtain ⟨h,tail,_,part,_,_,hdr,kind,valid⟩ := specialPrefix d false bs pc len depth w (.call id) (by intro _ _ eq;cases eq) hit
  subst h
  cases tail with
  | nil => contradiction
  | cons k wire => cases kind;exact ⟨valid,wire,part⟩

theorem batchPrefix (d : Directory) (bs : Bytes) (pc len depth w : Nat) (b : ReleaseBatch.Batch)
    (hit : source d false bs pc len depth=.atom w (.batch b)) :
    ∃ wire rest,(bs.drop pc).take len=176::62::wire ∧
      ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) wire=some (b,rest) ∧
      w=2+wire.length-rest.length ∧ depth<RoutineDepth.repeatLimit := by
  obtain ⟨h,tail,rest,part,raw,size,hdr,kind⟩ := specialPrefix d false bs pc len depth w (.batch b) (by intro _ _ eq;cases eq) hit
  subst h
  cases tail with
  | nil => contradiction
  | cons k wire =>
    cases kind
    have framed := raw
    simp [frame,guard,Option.bind_eq_some_iff] at framed
    obtain ⟨bound,read⟩ := framed
    exact ⟨wire,rest,part,read,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using size,bound⟩

theorem bankPrefix (d : Directory) {mode : Bool} (bs : Bytes) (pc len depth w dst kind id : Nat) (age : Option (UInt8 × Nat))
    (hit : source d mode bs pc len depth=.atom w (.bank dst kind id age)) :
    ∃ h k wire rest,(bs.drop pc).take len=h::k::wire ∧ h.toNat/16=11 ∧ dst=h.toNat%16 ∧
      kind=k.toNat ∧ 64≤kind ∧ kind≤166 ∧ bankFrame dst kind wire=some (.special (.bank dst kind id age) rest) ∧
      w=2+wire.length-rest.length := by
  obtain ⟨h,tail,rest,part,raw,wid,fam,dest,k,head,code⟩ :=
    specialPrefix d mode bs pc len depth w (.bank dst kind id age) (by intro _ _ eq;cases eq) hit
  cases tail with
  | nil => contradiction
  | cons k' wire =>
    cases head
    simp only [frame,show (h.toNat/16!=11)=false by simp [fam],Bool.false_eq_true,if_false] at raw
    split at raw
    · split at raw <;> cases raw
    split at raw
    · simp [guard,Option.bind_eq_some_iff] at raw
    split at raw
    · simp [guard,Option.bind_eq_some_iff] at raw
    split at raw
    · rename_i bound
      simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
      subst dst kind
      exact ⟨h,k,wire,rest,part,fam,rfl,rfl,bound.1,bound.2,
        raw,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using wid⟩
    · split at raw <;> first | contradiction | simp [Option.bind_eq_some_iff] at raw

theorem ordinary (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat) (refs : List (Ordinal m))
    (ifs : Nat) (f : Frame m) (h : UInt8) (header : octet f (p.bytes pc)=h) (family : h.toNat/16≠11) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.ordinary h pc w) f := by
  rw [atom,TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat header) (by have := h.toNat_lt;omega),if_neg family]
  simp

theorem policy (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat) (refs : List (Ordinal m))
    (ifs : Nat) (f : Frame m) (h k : UInt8) (header : octet f (p.bytes pc)=h) (kind : octet f (p.bytes (pc+1))=k)
    (family : h.toNat/16=11) (code : k.toNat<62 ∨ 166<k.toNat) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.policy h k pc w) f := by
  rw [atom,TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat header) (by have := h.toNat_lt;omega),if_pos family,
      TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat kind) (by have := k.toNat_lt;omega)]
  simp [show k.toNat≠62 by omega,show k.toNat≠63 by omega,show ¬(64≤k.toNat ∧ k.toNat≤166) by omega]

private def selected (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (p : Pins n m) (h k : UInt8) : Plan m :=
  if k.toNat=62 then if defs then reject else a.batch pc w (fun id ord => call (.index ord::refs) ifs id)
  else if k.toNat=63 then if defs then reject else
    .uleb (fun j => p.bytes (pc+2+j)) (w-2) 254 fun id used => if used+2=w then call refs ifs id else reject
  else if 64≤k.toNat ∧ k.toNat≤166 then a.bank h k pc w else a.policy h k pc w

private theorem selected_eq (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m) (h k : UInt8) (fam : h.toNat/16=11)
    (physical : octet f (p.bytes pc)=h ∧ octet f (p.bytes (pc+1))=k) :
    eval (atom p a defs call pc w refs ifs) f=eval (selected a defs call pc w refs ifs p h k) f := by
  rw [atom,TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat physical.1) (by have := h.toNat_lt;omega),if_pos fam,
      TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat physical.2) (by have := k.toNat_lt;omega)]
  simp [selected]

theorem named (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m) (h k : UInt8) (fam : h.toNat/16=11)
    (bound : 64≤k.toNat ∧ k.toNat≤166) (physical : octet f (p.bytes pc)=h ∧ octet f (p.bytes (pc+1))=k) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.bank h k pc w) f := by
  rw [selected_eq _ _ _ _ _ _ _ _ _ _ _ fam physical]
  simp [selected,show k.toNat≠62 by omega,show k.toNat≠63 by omega,bound]

theorem batch (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m)
    (physical : octet f (p.bytes pc)=176 ∧ octet f (p.bytes (pc+1))=62) :
    eval (atom p a defs call pc w refs ifs) f=
      if defs then none else eval (a.batch pc w (fun id ord => call (.index ord::refs) ifs id)) f := by
  rw [selected_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) physical]
  cases defs <;> rfl

theorem nestedCall (p : Pins n m) (a : Arms m) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m)
    (physical : octet f (p.bytes pc)=176 ∧ octet f (p.bytes (pc+1))=63) :
    eval (atom p a true call pc w refs ifs) f=none := by
  rw [selected_eq _ _ _ _ _ _ _ _ _ _ _ (by decide) physical];rfl

end RegScript.NanoBase.TapeBytes

namespace RegScript.NanoBase.MountedTrace
open ProgramTokens ReleaseControl CandidateProbe MountedScan PresentedExecution TapeWalk

theorem prefixAt (s : PresentedFrame.Shape) (extra : Nat) (f : Frame (M s extra))
    (a : Frame (PresentedAdmission.size s))
    (kept : (PresentedScan.retained s).get ((MountedSeed.scan s extra).get f)=a)
    (pc len : Nat) (data rest : Bytes) (part : (((registers s a).bytes.toList).drop pc).take len=data++rest) :
    ∀ j (fit : j<data.length),octet f ((ports s extra).bytes (pc+j))=data[j] := by
  intro j fit
  let bs := (registers s a).bytes.toList
  have local_ : ((bs.drop pc).take len)[j]?=some data[j] := by rw [part,List.getElem?_append_left fit,List.getElem?_eq_getElem fit]
  rw [List.getElem?_take] at local_
  split at local_
  · rw [List.getElem?_drop] at local_
    obtain ⟨inside,b⟩ := List.getElem?_eq_some_iff.mp local_
    have bound : pc+j<PresentedScan.cap s := by simpa [bs] using inside
    exact (TapeBytes.byte s 64 RawSpend.cells (workspace extra) f a kept (pc+j) bound).trans b
  · contradiction

theorem ordinaryPins (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (held : holds i refs os f st) {pc len w : Nat} {h : UInt8} {args : Bytes}
    (tok : reader i pc len refs.length=.atom w (.ordinary h args)) :
    w=1+args.length ∧ ∀ j (hj : j<(h::args).length),octet f ((ports s extra).bytes (pc+j))=(h::args)[j] := by
  obtain ⟨_,_,record⟩ := held.1.record
  obtain ⟨width,rest,part⟩ := TapeBytes.ordinaryPrefix _ _ _ _ _ _ _ _ _ tok
  exact ⟨width,prefixAt s extra f i.admission record.2 pc len (h::args) rest part⟩

end RegScript.NanoBase.MountedTrace
