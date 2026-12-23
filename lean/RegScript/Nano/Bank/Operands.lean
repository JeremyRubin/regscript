import RegScript.Nano.Control.AtomBytes
import RegScript.Nano.Walk.Bank

set_option maxRecDepth 8192
namespace RegScript.NanoBase.TapeBytes
open ReleaseControl ProgramTokens

/-- The age selector and optional high byte or ULEB distance consume exactly the
prefix before the next opcode. Extended banks consume one explicit ID. -/
def AgeFields (kind : Nat) (age : Option (UInt8 × Nat)) (wire rest : Bytes) : Prop :=
  if kind/16=4 ∨ kind=160 ∨ kind=166 then
    ∃ b payload,wire=b::payload ∧ ∃ n,age=some (b,n) ∧
      if 240≤b.toNat ∧ b.toNat≤247 then ∃ hi : UInt8, payload=hi::rest ∧ n=hi.toNat
      else if b=255 then ReleaseBatch.u32 payload=some (n,rest) else n=0 ∧ payload=rest
  else age=none ∧ wire=rest

private theorem ageFields (dst kind selected id : Nat) (wire rest : Bytes) (age : Option (UInt8 × Nat))
    (read : bankBody dst kind selected wire ReleaseBatch.u32=some (.special (.bank dst kind id age) rest)) :
    id=selected ∧ AgeFields kind age wire rest := by
  by_cases aged : kind/16=4 ∨ kind=160 ∨ kind=166
  · have yes : (decide (kind/16=4) || (decide (kind=160) || decide (kind=166)))=true := by simpa using aged
    cases wire with
    | nil => simp [bankBody,yes] at read
    | cons b bs =>
      by_cases pair : 240≤b.toNat ∧ b.toNat≤247
      · cases bs with
        | nil => simp [bankBody,yes,pair] at read
        | cons hi rest =>
          simp [bankBody,yes,pair] at read
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
          rw [AgeFields,if_pos aged]
          exact ⟨rfl,b,hi::rest,rfl,hi.toNat,rfl,by rw [if_pos pair]; exact ⟨hi,rfl,rfl⟩⟩
      by_cases far : b=255
      · cases raw : ReleaseBatch.u32 bs with
        | none => simp [bankBody,yes,far,raw] at read
        | some pair =>
          obtain ⟨n,after⟩ := pair
          simp [bankBody,yes,far,raw] at read
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
          refine ⟨rfl,?_⟩
          rw [AgeFields,if_pos aged]
          exact ⟨b,bs,rfl,n,by rw [far],by rw [if_neg pair,if_pos far];exact raw⟩
      · simp [bankBody,yes,if_neg pair,far] at read
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
        refine ⟨rfl,?_⟩
        rw [AgeFields,if_pos aged]
        exact ⟨b,bs,rfl,0,rfl,by rw [if_neg pair,if_neg far];exact ⟨rfl,rfl⟩⟩
  · have no : (decide (kind/16=4) || (decide (kind=160) || decide (kind=166)))=false := by simpa using aged
    simp [bankBody,no] at read
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := read
    simp [AgeFields,aged]

theorem bankFields (dst kind id : Nat) (age : Option (UInt8 × Nat)) (wire rest : Bytes)
    (ok : bankFrame dst kind wire=some (.special (.bank dst kind id age) rest)) :
    dst<15 ∧ (if kind<160 then id=kind%16 ∧ AgeFields kind age wire rest else
      ∃ b payload,wire=b::payload ∧ id=b.toNat ∧ AgeFields kind age payload rest) := by
  by_cases reg : dst<15
  · refine ⟨reg,?_⟩
    by_cases short : kind<160
    · rw [if_pos short]
      exact ageFields dst kind _ _ _ _ _ (by cases wire <;> simpa [bankFrame,reg,guard,show ¬kind≥160 by omega] using ok)
    · rw [if_neg short]
      cases wire with
      | nil => simp [bankFrame,reg,guard,show kind≥160 by omega] at ok
      | cons b payload =>
        exact ⟨b,payload,rfl,ageFields dst kind _ _ _ _ _ (by cases payload <;> simpa [bankFrame,reg,guard,show kind≥160 by omega] using ok)⟩
  · simp [bankFrame,reg,guard,failure] at ok

theorem AgeFields.suffix (h : AgeFields kind age wire rest) : rest <:+ wire := by
  unfold AgeFields at h
  split at h
  · obtain ⟨b,tail,rfl,n,_,read⟩ := h
    split at read
    · obtain ⟨hi,rfl,_⟩ := read
      exact (List.suffix_cons ..).trans (List.suffix_cons ..)
    split at read
    · exact (ReleaseBatch.u32_suffix read).trans (List.suffix_cons ..)
    · rw [←read.2];exact List.suffix_cons ..
  · rw [h.2];exact ⟨[],rfl⟩

end RegScript.NanoBase.TapeBytes

namespace RegScript.NanoBase.WalkBank
open CandidateProbe OperandFrame ControlBranch

abbrev family (kind : Nat) := if kind<160 then (kind-64)/16 else kind-160

/-- Short IDs come from the kind nibble. Extended IDs come from the
third physical byte, including a rejected out-of-range label. -/
theorem select (state : Layout (StoreFrame.size bs cs) m) (bytes : UlebSelect.BytePins m) (fee : Nat → Body m)
    (h k : UInt8) (pc width id : Nat) (f : Frame m) (dest : h.toNat%16<15)
    (kind : 64≤k.toNat ∧ k.toNat≤166)
    (operand : if k.toNat<160 then id=k.toNat%16 else 3≤width ∧ (octet f (bytes (pc+2))).toNat=id) :
    let reg := state.inside ((StoreFrame.store bs cs).register ⟨h.toNat%16,dest⟩)
    eval (plan state bytes fee h k pc width) f=
      if front k.toNat id then eval (use state bytes fee reg 7 pc width false (id &&& 0xbf)) f
      else eval (use state bytes fee reg (family k.toNat) pc width (k.toNat<160) id) f := by
  intro reg
  by_cases short : k.toNat<160
  · rw [if_pos short] at operand
    subst id
    simp [plan,dest,family,short,reg,front,show k.toNat≠162 by omega,show ¬ k.toNat<64 by omega,show ¬166<k.toNat by omega]
  · rw [if_neg short] at operand
    have numeric : TapeInvocation.readWord f (bytes (pc+2))=id := operand.2
    simp only [plan,dest,dif_pos,show ¬(k.toNat<64 ∨ 166<k.toNat) by omega,if_false,
      short,decide_false,show ¬width<3 by omega,family]
    by_cases inRange : id≤(if k.toNat=162 then 255 else bs-1)
    · rw [TapeInvocation.selectWord _ _ _ _ _ numeric inRange]
      split <;> rfl
    · have other : k.toNat≠162 := by
        intro eq
        have limit := (octet f (bytes (pc+2))).toNat_lt
        rw [if_pos eq] at inRange
        omega
      rw [if_neg other] at inRange
      have beyond : ¬id<bs := by omega
      simp only [other,if_false,front,beq_eq_false_iff_ne.mpr other,Bool.false_and,Bool.false_eq_true]
      change (if TapeInvocation.readWord f (bytes (pc+2))≤bs-1 then _ else none)=_
      rw [numeric,if_neg inRange,use,dif_neg beyond];rfl

end RegScript.NanoBase.WalkBank

namespace RegScript.NanoBase.MountedTrace
open PresentedExecution TapeWalk TapeRefinement MountedScan CandidateProbe ControlBranch OperandFrame

private abbrev cs := RawSpend.cells

/-- A scanned named-bank atom enters its numbered bank on the live
caller store. The age selector and encoded distance stay on those same
wire pins for the PEEK arm. -/
theorem namedBank (i : Input s extra) (arms : Handlers (M s extra)) (defs : Bool) (call : Call (M s extra))
    (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State) (held : holds i refs os f st)
    (pc len w ifs dst kind id : Nat) (age : Option (UInt8 × Nat)) (tok : reader i pc len refs.length=.atom w (.bank dst kind id age)) :
    let p := ports s extra
    let work := workspace extra
    let state := PresentedWalk.store s 64 cs work
    let bytes := p.bytes
    let fee := fun amount => PresentedWalk.cost s 64 cs work amount 0
    let ops := PresentedWalk.arms s 64 cs work (by decide) arms
    ∃ (valid : dst<15) (wire rest : List UInt8), TapeBytes.AgeFields kind age wire rest ∧
      (∀ j (ok : j<wire.length),octet f (bytes (pc+(if kind<160 then 2 else 3)+j))=wire[j]) ∧
      w=(if kind<160 then 2 else 3)+wire.length-rest.length ∧
      eval (atom p ops defs call pc w refs ifs) f =
        if WalkBank.front kind id then
          eval (WalkBank.use state bytes fee (state.inside ((StoreFrame.store 64 cs).register ⟨dst,valid⟩))
            7 pc w false (id &&& 0xbf)) f
        else eval (WalkBank.use state bytes fee (state.inside ((StoreFrame.store 64 cs).register ⟨dst,valid⟩))
          (WalkBank.family kind) pc w (kind<160) id) f := by
  obtain ⟨h,k,data,rest,part,fam,rfl,rfl,lo,hi,raw,extent⟩ := TapeBytes.bankPrefix _ _ _ _ _ _ _ _ _ _ tok
  obtain ⟨valid,label⟩ := TapeBytes.bankFields _ _ _ _ _ _ raw
  obtain ⟨_,_,rec⟩ := held.1.record
  have pins := prefixAt s extra f i.admission rec.2 pc len (h::k::data) [] (by simpa using part)
  have selected := TapeBytes.named (ports s extra) (PresentedWalk.arms s 64 cs (workspace extra) (by decide) arms)
    defs call pc w refs ifs f h k fam ⟨lo,hi⟩ ⟨pins 0 (by simp),pins 1 (by simp)⟩
  dsimp only
  rw [selected]
  let state := PresentedWalk.store s 64 cs (workspace extra)
  let bytes := (ports s extra).bytes
  let fee := fun amount => PresentedWalk.cost s 64 cs (workspace extra) amount 0
  by_cases short : k.toNat<160
  · rw [if_pos short] at label
    refine ⟨valid,data,rest,label.2,?_,by simpa [short] using extent,?_⟩
    · intro j hj
      rw [if_pos short,show pc+2+j=pc+(j+2) by omega]
      exact pins (j+2) (by simp;omega)
    · exact WalkBank.select state bytes fee h k pc w id f valid ⟨lo,hi⟩ (by simpa only [if_pos short] using label.1)
  · rw [if_neg short] at label
    obtain ⟨b,wire,rfl,rfl,framed⟩ := label
    have suffix := framed.suffix.length_le
    refine ⟨valid,wire,rest,framed,?_,by simpa [short,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using extent,?_⟩
    · intro j hj
      rw [if_neg short,show pc+3+j=pc+(j+3) by omega]
      exact pins (j+3) (by simp;omega)
    · apply WalkBank.select state bytes fee h k pc w b.toNat f valid ⟨lo,hi⟩
      rw [if_neg short]
      exact ⟨by simp only [List.length_cons] at extent;omega,congrArg UInt8.toNat (pins 2 (by simp))⟩

end RegScript.NanoBase.MountedTrace
