import ExecSighashSource
import ExecSighashIndex

/-! Execute SIGHASH up to the cache lookup. Register lookup happens
  after charging, and a malformed value never reaches the cache. -/
namespace RegScript.RV64.SailProof.BaseOp.Sighash

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {text : List Nat} {pc start source byte fuel len p : Nat} {operand flag : UInt8}
  {rest : Bytes} {work : Work}
  {file : Register → Bytes}

open VM.CCrypto

/-- The only post-debit writes are the optional register span. -/
def FlagResult (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc start : Nat) (a : RAM) (operand : UInt8) (resolved : Option UInt8) :=
  let reject := ∃ z : RAM, (∀ i, i < base v+528 ∨ base v+544 ≤ i → z i = a i) ∧
    PolicyOp.Answer text domain s v pc z false
  match resolved with
  | none => reject
  | some flag =>
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ∃ z : RAM, (∀ i, i < base v+528 ∨ base v+544 ≤ i → z i = a i) ∧
        ByteCaller domain v u pc z ∧ rv.mask (u 11) 255 = flag.toNat ∧ u 19 = (sighashSlot flag).toNat ∧
        (if operand &&& 0x40 == 0 then
          u 12 = 2^64-1 ∧ Link.AtPC text domain s n (start+482) u z
        else Link.AtPC text domain s n (start+375) u z)
    else reject

private theorem FlagCode.validate (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+366) w m) (active : ByteCaller domain v w pc m)
    (value : rv.mask (w 11) 255 = flag.toNat) (mode : Unpositioned w operand)
    (same : ∀ i, i < base v+528 ∨ base v+544 ≤ i → m i = a i) :
    FlagResult text domain s v pc start a operand (some flag) := by
  have valid := code.index bytes layout image hit active value mode
  unfold FlagResult
  dsimp only
  split at valid <;> rename_i ok
  · rw [if_pos ok]
    obtain ⟨_,_,ready,raw,index,site,next⟩ := valid
    obtain ⟨u,n,result⟩ := code.route image next ready raw index site
    exact ⟨u,n,m,same,result⟩
  rw [if_neg ok]
  exact ⟨m,same,valid⟩

private theorem literalBits (tag : UInt8) (small : tag.toNat < 16) :
    (7 ≥ tag.toNat ↔ (expanded tag &&& 0x40 == 0) = true) ∧
    ¬ (16 ≤ (expanded tag &&& 0xbf).toNat ∧ (expanded tag &&& 0xbf).toNat < 31) ∧
    rv.mask (rv.join (rv.left (rv.right tag.toNat 2) 7) (rv.mask tag.toNat 3)) 255 =
      (expanded tag &&& 0xbf).toNat := by
  exact (show ∀ i : Fin 256, let t := UInt8.ofFin i
    t.toNat < 16 → (7 ≥ t.toNat ↔ (expanded t &&& 0x40 == 0) = true) ∧
    ¬ (16 ≤ (expanded t &&& 0xbf).toNat ∧ (expanded t &&& 0xbf).toNat < 31) ∧
    rv.mask (rv.join (rv.left (rv.right t.toNat 2) 7) (rv.mask t.toNat 3)) 255 =
      (expanded t &&& 0xbf).toNat by decide +kernel) tag.toFin small

private theorem registerBits (tag : UInt8) (high : ¬tag.toNat < 16) (low : tag.toNat ≤ 47) :
    (31 ≥ tag.toNat ↔ (expanded tag &&& 0x40 == 0) = true) ∧
    (expanded tag &&& 0xbf).toNat = 16 + (tag%16).toNat ∧
    rv.mask tag.toNat 15 = (tag%16).toNat ∧ (tag%16).toNat ≤ 15 :=
  (show ∀ i : Fin 256, let t := UInt8.ofFin i
    ¬t.toNat < 16 → t.toNat ≤ 47 →
    (31 ≥ t.toNat ↔ (expanded t &&& 0x40 == 0) = true) ∧
    (expanded t &&& 0xbf).toNat = 16 + (t%16).toNat ∧
    rv.mask t.toNat 15 = (t%16).toNat ∧ (t%16).toNat ≤ 15 by decide +kernel) tag.toFin high low

theorem FlagCode.resolve (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+87) w m) (active : ByteCaller domain v w pc m)
    (field : readLE m 1 (base v+8) = operand.toNat) (low : operand.toNat ≤ 47)
    (mapped : Mapped domain 1 (base v+8)) (table : Mapped domain 16 (base v+528))
    (data : PolicyOp.VerifyMachine domain v m work)
    (lookup : 25 ≤ work.remaining.toNat →
      let a := receipt v m (bodyCost work 25)
      ∀ u n (sel : UInt8), sel.toNat ≤ 15 → ByteCaller domain v u pc a → u 10 = v 10 →
        u 12 = base v+528 → SourceOp.Args u (start+355) sel → Link.AtPC text domain s n source u a →
        SourceOp.Reads text domain s u (start+355) a
          (if h : sel.toNat < 15 then some (file ⟨sel.toNat,h⟩) else none)) :
    if 25 ≤ work.remaining.toNat then
      FlagResult text domain s v pc start (receipt v m (bodyCost work 25)) (expanded operand)
        (VM.hashType {registers := file} (expanded operand))
    else PolicyOp.Answer text domain s v pc m false := by
  let a := receipt v m (bodyCost work 25)
  have paid := code.pay bytes layout image hit active data field mapped
  split <;> rename_i enough
  case isFalse =>
    rw [if_neg enough] at paid
    exact paid
  rw [if_pos enough] at paid
  obtain ⟨t,_,live,raw,number,next⟩ := paid
  have select (i : Nat) :
      let u := put t 21 i
      ByteCaller domain v u pc a ∧
      runSegment (loadLinked text 0) rv 1 (start+349) u =
        if operand.toNat < 16 then .tail (address (start+362)) u
        else .tail (address (start+350)) u := by
    refine ⟨⟨live.toFrame.put 21 _ (by decide),live.machine,live.dest,live.reader⟩,?_⟩
    rw [code.select,show put t 21 i 20 = operand.toNat from raw,show put t 21 i 10 = 16 from number]
  by_cases small : operand.toNat < 16
  · rw [if_pos small] at next
    obtain ⟨mode,literal,val⟩ := literalBits operand small
    obtain ⟨ready,branch⟩ := select 7
    rw [if_pos small] at branch
    have startLit := next.then_tail image (by decide) (code.threshold rv t)
    have done := (startLit.then_tail image (by decide) branch).then_tail image (by decide)
      (code.literal rv _)
    have decoded : VM.hashType {registers := file} (expanded operand) =
        some (expanded operand &&& 0xbf) := by
      unfold VM.hashType
      dsimp only
      rw [dif_neg literal]
      rfl
    rw [decoded]
    apply code.validate bytes layout image done _ _ _ (fun _ _ => rfl)
    · unfold literalRegs
      iterate 4 refine ByteCaller.temp ?_ _ _ (by decide)
      exact ready
    · rw [← raw] at val
      exact val
    · change 7 ≥ t 20 ↔ _
      rw [raw]
      exact mode
  rw [if_neg small] at next
  obtain ⟨mode,sourceEq,selector,bound⟩ := registerBits operand small low
  obtain ⟨ready,branch⟩ := select 31
  rw [if_neg small] at branch
  have go := (next.then_tail image (by decide) (code.register rv t)).then_tail image (by decide) branch
  have site : Unpositioned (put t 21 31) (expanded operand) := by
    change 31 ≥ t 20 ↔ _
    rw [raw]
    exact mode
  obtain ⟨u,n,frame,machine,out,abi,held,call⟩ :=
    code.invoke (sel := operand%16) image go ready data.room
      ((congrArg (fun x => rv.mask x 15) raw).trans selector) site
  have result := lookup enough u n (operand%16) bound frame machine out abi call
  by_cases valid : (operand%16).toNat < 15
  case neg =>
    rw [dif_neg valid] at result
    obtain ⟨_,f,restore,zero,back⟩ := result
    have check := code.status f
    rw [if_pos zero] at check
    have restored : ByteCaller domain v f pc a :=
      ⟨frame.toFrame.keep restore (fun _ _ _ => rfl), (restore 8 rfl).trans frame.machine,
        (restore 9 rfl).trans frame.dest, (restore 18 rfl).trans frame.reader⟩
    have bad : (expanded operand &&& 0xbf) = 31 := UInt8.toNat_inj.mp (by
      rw [sourceEq]; change _ = 31; omega)
    have no : VM.hashType {registers := file} (expanded operand) = some 31 := by
      simp only [VM.hashType, bad]
      rfl
    rw [no]
    unfold FlagResult
    dsimp only
    rw [if_neg (by decide)]
    exact ⟨a,fun _ _ => rfl,abort bytes layout image (back.then_tail image (by decide) check) restored⟩
  rw [dif_pos valid] at result
  obtain ⟨ptr,answer,value,_⟩ := result
  let r : Register := ⟨(operand%16).toNat,valid⟩
  have selected : VM.hashType {registers := file} (expanded operand) = single (file r) := by
    unfold VM.hashType
    dsimp only
    rw [dif_pos (by omega)]
    have eq : (⟨(expanded operand &&& 0xbf).toNat-16,by omega⟩ : Register) = r :=
      Fin.ext (by dsimp only [r]; omega)
    rw [eq]
    change (match file r with | [b] => some b | _ => none) = _
    cases file r with
    | nil => rfl
    | cons b tail => cases tail <;> rfl
  rw [selected]
  let z := SourceOp.output u ptr (file r).length a

  have outside (i : Nat) (away : i < base v+528 ∨ base v+544 ≤ i) : z i = a i :=
    SourceOp.output.keep (by omega)
  have reply := code.returned (xs := file r) bytes layout image frame table held out answer value
  dsimp only at reply
  cases resolved : single (file r) with
  | none =>
    rw [resolved] at reply
    exact ⟨z,outside,reply⟩
  | some b =>
    rw [resolved] at reply
    obtain ⟨_,_,live',flag,mode',done⟩ := reply
    exact code.validate bytes layout image done live' flag mode' outside

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
