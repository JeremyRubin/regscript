import RegScript.ReleaseControl.Admission
import RegScript.Nano.Control.TapeCall

namespace RegScript.NanoBase.TapeBytes
open ProgramTokens ReleaseControl ControlBranch TapeWalk CandidateProbe

private def special (d : Directory) (mode : Option Nat) (h : UInt8) (tail : Bytes) : Atom → Prop
  | .ordinary .. => False
  | .call dir => (h=92 ∨ h=94) ∧ dir.target.id<d.routines.length ∧
      (h=94 → mode=none) ∧ dir.restore=(if h=94 then d.returns[dir.target.id]? else none)
  | .batch _ => h=93
  | .bank dst kind _ _ => h.toNat/16=11 ∧ dst=h.toNat%16 ∧ ∃ k,tail.head?=some k ∧ kind=k.toNat

private theorem specialHeader (d : Directory) (mode : Option Nat) (depth : Nat) (h : UInt8) (tail : Bytes) (a : Atom) (r : Bytes)
    (hit : frame d mode depth h tail=some (.special a r)) : special d mode h tail a := by
  have original := hit
  unfold frame at hit
  by_cases call : h=92 ∨ h=94
  · rw [if_pos call] at hit
    have modeOk : h=94 → mode=none := by
      intro yes
      subst h
      cases mode with
      | none => rfl
      | some base => simp [directFrame,guard,failure] at hit
    simp only [directFrame,bind,Option.bind_eq_some_iff,Prod.exists] at hit
    obtain ⟨_,_,c,t,_,_,_,end_⟩ := hit
    split at end_
    · cases end_
    obtain ⟨mask,found,done⟩ := Option.bind_eq_some_iff.mp end_
    cases done
    refine ⟨call,call_bound _ _ _ _ _ _ _ original,modeOk,?_⟩
    simp [found]
  rw [if_neg call] at hit
  by_cases batch : h=93 <;> simp only [batch,if_true,if_false] at hit
  · obtain ⟨result,_,done⟩ := Option.bind_eq_some_iff.mp hit
    cases result with
    | marker => cases done
    | parsed => cases done; exact batch
  by_cases cond : h=83 <;> simp only [cond,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases hash : h.toNat/16 = 1 <;> simp only [hash,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases constant : h.toNat/16 = 2 <;> simp only [constant,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases digits : h.toNat/16 = 9 <;> simp only [digits,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases reduction : h.toNat/16 = 10 <;> simp only [reduction,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases equal : h.toNat/16 = 12 <;> simp only [equal,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases slice : h.toNat/16 = 3 <;> simp only [slice,if_true,if_false] at hit
  · simp [Option.bind_eq_some_iff] at hit
  split at hit
  · simp [Option.bind_eq_some_iff] at hit
  by_cases family : h.toNat/16 != 11
  · simp [family,Option.bind_eq_some_iff] at hit
  · have fam : h.toNat/16=11 := by simpa using family
    cases tail with
    | nil => simp [family] at hit
    | cons k rest =>
      simp only [family,Bool.false_eq_true,if_false] at hit
      split at hit
      · cases hit
      split at hit
      · obtain ⟨id,age,rfl⟩ := bank_shape hit
        exact ⟨fam,rfl,k,rfl,rfl⟩
      simp [Option.bind_eq_some_iff] at hit

/-- Recover the exact successful release frame at an ordinary token. -/
theorem ordinaryFrame (d : Directory) (mode : Option Nat) (bytes : Bytes) (pc len depth w : Nat) (h : UInt8) (args : Bytes)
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
theorem ordinaryPrefix (d : Directory) (mode : Option Nat) (bytes : Bytes) (pc len depth w : Nat) (h : UInt8) (args : Bytes)
    (hit : source d mode bytes pc len depth=.atom w (.ordinary h args)) :
    w=1+args.length ∧ ∃ rest,(bytes.drop pc).take len=(h::args)++rest := by
  obtain ⟨size,tail,rest,part,raw⟩ := ordinaryFrame d mode bytes pc len depth w h args hit
  exact ⟨size,rest,part.trans (congrArg (List.cons _) (ReleaseControl.frame_parts _ _ _ _ _ _ raw))⟩

private theorem specialPrefix (d : Directory) (mode : Option Nat) (bs : Bytes) (pc len depth w : Nat) (op : Atom)
    (typed : ∀ h args, op≠.ordinary h args)
    (hit : source d mode bs pc len depth=.atom w op) :
    ∃ h tail rest,(bs.drop pc).take len=h::tail ∧ frame d mode depth h tail=some (.special op rest) ∧
      w=1+tail.length-rest.length ∧ special d mode h tail op := by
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

/-- The return mask and declaration are selected by the raw ID. Inside
a definition the callee must precede the caller, even for aliases. -/
theorem callPrefix (d : Directory) {mode : Option Nat} (bs : Bytes) (pc len depth w : Nat) (dir : Direct)
    (hit : source d mode bs pc len depth=.atom w (.call dir)) :
    dir.target.id<d.routines.length ∧ ∃ h wire rest,(bs.drop pc).take len=h::wire ∧
      (h=92 ∨ h=94) ∧ (h=94 → mode=none) ∧ dir.restore=(if h=94 then d.returns[dir.target.id]? else none) ∧
      dir.banks=d.cursorBanks ∧ callMarker d mode dir.target.id=false ∧
      ReleaseBatch.record (arities d) d.cursorBanks.length wire=some (dir.target,rest) ∧
      w=1+wire.length-rest.length := by
  obtain ⟨h,wire,rest,part,raw,wid,header,valid,nested,restore⟩ :=
    specialPrefix d mode bs pc len depth w (.call dir) (by intro _ _ eq;cases eq) hit
  obtain ⟨banks,mark,read⟩ := call_wire raw
  exact ⟨valid,h,wire,rest,part,header,nested,restore,banks,mark,read,wid⟩

theorem batchPrefix (d : Directory) {mode : Option Nat} (bs : Bytes) (pc len depth w : Nat) (b : ReleaseBatch.Batch)
    (hit : source d mode bs pc len depth=.atom w (.batch b)) :
    ∃ wire rest,(bs.drop pc).take len=93::wire ∧
      ReleaseBatch.read (arities d) d.cursorBanks (callMarker d mode) wire=some (.parsed b rest) ∧
      w=1+wire.length-rest.length := by
  obtain ⟨_,tail,rest,part,raw,size,rfl⟩ := specialPrefix d mode bs pc len depth w (.batch b) (by intro _ _ eq;cases eq) hit
  exact ⟨tail,rest,part,batch_wire _ _ _ _ _ _ _ raw,size⟩

theorem bankPrefix (d : Directory) {mode : Option Nat} (bs : Bytes) (pc len depth w dst kind id : Nat) (age : Option BankAge)
    (hit : source d mode bs pc len depth=.atom w (.bank dst kind id age)) :
    ∃ h k wire rest,(bs.drop pc).take len=h::k::wire ∧ h.toNat/16=11 ∧ dst=h.toNat%16 ∧
      kind=k.toNat ∧ 64≤kind ∧ kind≤166 ∧ bankFrame d.cursorBanks dst kind wire=some (.special (.bank dst kind id age) rest) ∧
      w=2+wire.length-rest.length := by
  obtain ⟨h,tail,rest,part,raw,wid,fam,dest,k,head,code⟩ :=
    specialPrefix d mode bs pc len depth w (.bank dst kind id age) (by intro _ _ eq;cases eq) hit
  obtain ⟨tag,wire,rfl,_,eq,bound,bank⟩ := bank_wire raw
  exact ⟨h,tag,wire,rest,part,fam,dest,eq,bound.1,bound.2,bank,
    by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using wid⟩

theorem ordinary (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat) (refs : List (Ordinal m))
    (ifs : Nat) (f : Frame m) (h : UInt8) (header : octet f (p.bytes pc)=h) (family : h.toNat/16≠11 ∧ ¬(h.toNat=92 ∨ h.toNat=93 ∨ h.toNat=94)) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.ordinary h pc w) f := by
  rw [atom,TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat header) (by have := h.toNat_lt;omega),
    if_neg family.2,if_neg family.1]
  simp

private theorem selected_eq (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m) (h k : UInt8) (fam : h.toNat/16=11)
    (physical : octet f (p.bytes pc)=h ∧ octet f (p.bytes (pc+1))=k) :
    eval (atom p a defs call pc w refs ifs) f =
      eval (if 64≤k.toNat ∧ k.toNat≤166 then a.bank h k pc w else a.policy h k pc w) f := by
  rw [atom,TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat physical.1) (by have := h.toNat_lt;omega),
      if_neg (by omega),if_pos fam,
      TapeInvocation.selectWord _ _ _ _ _ (congrArg UInt8.toNat physical.2) (by have := k.toNat_lt;omega)]
  simp

theorem policy (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat) (refs : List (Ordinal m))
    (ifs : Nat) (f : Frame m) (h k : UInt8) (header : octet f (p.bytes pc)=h) (kind : octet f (p.bytes (pc+1))=k)
    (family : h.toNat/16=11) (code : k.toNat<64 ∨ 166<k.toNat) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.policy h k pc w) f := by
  rw [selected_eq _ _ _ _ _ _ _ _ _ _ _ family ⟨header,kind⟩,if_neg (by omega)]

theorem named (p : Pins n m) (a : Arms m) (defs : Bool) (call : Call m) (pc w : Nat)
    (refs : List (Ordinal m)) (ifs : Nat) (f : Frame m) (h k : UInt8) (fam : h.toNat/16=11)
    (bound : 64≤k.toNat ∧ k.toNat≤166) (physical : octet f (p.bytes pc)=h ∧ octet f (p.bytes (pc+1))=k) :
    eval (atom p a defs call pc w refs ifs) f=eval (a.bank h k pc w) f := by
  rw [selected_eq _ _ _ _ _ _ _ _ _ _ _ fam physical]
  rw [if_pos bound]

end RegScript.NanoBase.TapeBytes
