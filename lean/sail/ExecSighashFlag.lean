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
  let reject := ∃ z : RAM, (∀ i, i < base v+536 ∨ base v+552 ≤ i → z i = a i) ∧
    PolicyOp.Answer text domain s v pc z false
  match resolved with
  | none => reject
  | some flag =>
    if (sighashSlot flag).toNat < 7 then
      ∃ u n, ∃ z : RAM, (∀ i, i < base v+536 ∨ base v+552 ≤ i → z i = a i) ∧
        ByteCaller domain v u pc z ∧ u 14 = flag.toNat ∧ u 19 = (sighashSlot flag).toNat ∧
        (if operand &&& 0x40 == 0 then
          u 12 = 2^64-1 ∧ Link.AtPC text domain s n (start+404) u z
        else Link.AtPC text domain s n (start+398) u z)
    else reject

private theorem FlagCode.validate (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+124) w m) (active : ByteCaller domain v w pc m)
    (value : w 14 = flag.toNat) (mapped : Mapped domain 1 (base v+16))
    (slot : readLE a 1 (base v+16) = operand.toNat)
    (same : ∀ i, i < base v+536 ∨ base v+552 ≤ i → m i = a i) :
    FlagResult text domain s v pc start a operand (some flag) := by
  have valid := code.index bytes layout image hit active value
  unfold FlagResult
  dsimp only
  split at valid <;> rename_i ok
  · rw [if_pos ok]
    obtain ⟨_,_,ready,raw,index,next⟩ := valid
    have input := (read_same 1 (base v+16) (fun i lo hi => same i (by omega))).trans slot
    obtain ⟨u,n,result⟩ := code.route image next ready raw index input mapped
    exact ⟨u,n,m,same,result⟩
  rw [if_neg ok]
  exact ⟨m,same,valid⟩

theorem FlagCode.resolve (code : FlagCode (loadLinked text 0) start source)
    (bytes : ByteCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+100) w m) (active : ByteCaller domain v w pc m)
    (field : readLE m 1 (base v+16) = operand.toNat)
    (mapped : Mapped domain 1 (base v+16)) (table : Mapped domain 16 (base v+536))
    (data : PolicyOp.VerifyMachine domain v m work)
    (lookup : 25 ≤ work.remaining.toNat →
      let a := receipt v m (bodyCost work 25)
      ∀ u n (r : Register), ByteCaller domain v u pc a → u 10 = v 10 → u 12 = base v+536 →
        SourceOp.Args u (start+118) r.val.toUInt8 → Link.AtPC text domain s n source u a →
        ∃ ptr, SourceOp.Back text domain s u (start+118) 1 (SourceOp.output u ptr (file r).length a) ∧
          SourceOp.Borrow domain (SourceOp.output u ptr (file r).length a) ptr (file r)) :
    if 25 ≤ work.remaining.toNat then
      FlagResult text domain s v pc start (receipt v m (bodyCost work 25)) operand
        (VM.hashType {registers := file} operand)
    else PolicyOp.Answer text domain s v pc m false := by
  let a := receipt v m (bodyCost work 25)
  have paid := code.pay bytes layout image hit active data field mapped
  split <;> rename_i enough
  case isFalse =>
    rw [if_neg enough] at paid
    exact paid
  rw [if_pos enough] at paid
  obtain ⟨_,_,live,raw,number,next⟩ := paid
  have := active.stack.top
  have := data.above
  have slot : readLE a 1 (base v+16) = operand.toNat :=
    (read_same _ _ (fun i lo hi => receipt_outside _ _ _ _ (by omega))).trans field
  let src := operand &&& 0xbf
  by_cases reg : 16 ≤ src.toNat ∧ src.toNat < 31
  case neg =>
    rw [if_neg reg] at next
    have literal : VM.hashType {registers := file} operand = some src := by
      unfold VM.hashType
      dsimp only
      rw [dif_neg reg]
      rfl
    rw [literal]
    exact code.validate bytes layout image next live raw mapped slot (fun _ _ => rfl)
  rw [if_pos reg] at next
  let r : Register := ⟨src.toNat-16,by omega⟩
  have selected : VM.hashType {registers := file} operand = single (file r) := by
    unfold VM.hashType
    dsimp only
    rw [dif_pos reg]
    change (match file r with | [b] => some b | _ => none) = _
    cases file r with
    | nil => rfl
    | cons b tail => cases tail <;> rfl
  rw [selected]
  obtain ⟨u,n,ready,machine,out,abi,call⟩ :=
    code.invoke (r := r) image next live data.room (number reg)
  obtain ⟨ptr,answer,value⟩ := lookup enough u n r ready machine out abi call
  let z := SourceOp.output u ptr (file r).length a
  have same (i : Nat) (away : i < base v+536 ∨ base v+552 ≤ i) : z i = a i :=
    SourceOp.output.keep (by omega)
  have result := code.returned bytes layout image ready table out answer value
  dsimp only at result
  cases resolved : single (file r) with
  | none =>
    rw [resolved] at result
    exact ⟨z,same,result⟩
  | some b =>
    rw [resolved] at result
    obtain ⟨_,_,frame,flag,done⟩ := result
    exact code.validate bytes layout image done frame flag mapped slot same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp.Sighash
