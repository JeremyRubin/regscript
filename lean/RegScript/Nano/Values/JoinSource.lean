import RegScript.Nano.Values.DigitsSource
import RegScript.Nano.Values.FieldJoin

namespace RegScript.NanoBase.WalkFields
open OperandFrame ReleaseMachine VM

/-- Cutting both operands to the output's live bit positions checks
the release JOIN_BITS bounds, including shifts beyond its width. -/
theorem joinBounds (a b shift out : Nat) :
    a<2^(8*out-shift) ∧ b<2^(min shift (8*out)) ↔ b<2^shift ∧ a*2^shift+b<256^out := by
  let n := 8*out
  have pow : 256^out=2^n := by simp [n,Nat.pow_mul]
  rw [pow]
  change a<2^(n-shift) ∧ b<2^(min shift n) ↔ b<2^shift ∧ a*2^shift+b<2^n
  by_cases fits : shift≤n
  · rw [Nat.min_eq_left fits]
    have powers : 2^n=2^(n-shift)*2^shift := by rw [←Nat.pow_add];congr 1;omega
    rw [powers]
    constructor
    · rintro ⟨hi,lo⟩
      have step := Nat.mul_le_mul_right (2^shift) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at step
      exact ⟨lo,by omega⟩
    · rintro ⟨lo,whole⟩
      exact ⟨Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) whole),lo⟩
  · rw [Nat.min_eq_right (by omega),show n-shift=0 by omega,Nat.pow_zero]
    have monotone : 2^n≤2^shift := Nat.pow_le_pow_right (by decide) (by omega)
    constructor
    · rintro ⟨hi,lo⟩
      have z : a=0 := by omega
      exact ⟨Nat.lt_of_lt_of_le lo monotone,by simpa [z] using lo⟩
    · rintro ⟨_,whole⟩
      by_cases empty_ : a=0
      · simp_all
      · have large := Nat.mul_le_mul_right (2^shift) (show 1≤a by omega)
        rw [Nat.one_mul] at large;omega

def joinResult (a b : Bytes) (shift out : Nat) : Option Bytes :=
  if a.length≤8 ∧ b.length≤8 ∧ shift≤64 ∧ out≤8 ∧ 0<out ∧
      unsigned a<2^(8*out-shift) ∧ unsigned b<2^(min shift (8*out)) then
    some (bigEndian (unsigned a*2^shift+unsigned b) out)
  else none

theorem joinResult_eq (a b : Bytes) (shift out : UInt8) : joinOut false a b shift out=joinResult a b shift.toNat out.toNat := by
  simp only [joinOut,joinResult,CSource.ReleaseFieldOps.joinedSpec,CSource.ReleaseFieldOps.fixed,Bool.false_eq_true,
    if_false,guard,bind,pure,joinBounds]
  split <;> rename_i size
  · simp only [Option.bind_some]
    split <;> rename_i low
    · simp only [Option.bind_some]
      split <;> rename_i width
      · rw [if_pos ⟨size.1,size.2,low.1,width.2.1,width.1,low.2,width.2.2⟩]
      · rw [if_neg (fun h => width ⟨h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2⟩)]
    · change none=_
      rw [if_neg (fun h => low ⟨h.2.2.1,h.2.2.2.2.2.1⟩)]
  · change none=_
    rw [if_neg (fun h => size ⟨h.1,h.2.1⟩)]

set_option linter.unusedSimpArgs false in
theorem joinSource (host : Host) (os : List Nat) (pc : Nat) (h x y shift out : UInt8) (st : State)
    (family : h.toNat/16=4) (fits : StoreFrame.fits bs cs st) :
    ordinary host os pc h [x,y,shift,out] st =
      (ReleaseMachine.source os.head? x {st with code:=[y,shift,out]}).bind (fun a =>
        (ReleaseMachine.source os.head? y {a.2 with code:=[shift,out]}).bind (fun b =>
          (joinResult a.1 b.1 shift.toNat out.toNat).bind (fun v =>
            (ReleaseMachine.write (h.toNat%16) v {b.2 with code:=[]}).map Prod.snd))) := by
  have fam : (ReleaseMachine.family h).val=4 := family
  have op : execute host os pc h=ReleaseMachine.joinBits false os.head? (h.toNat%16) := by simp [execute,fam,CSource.BaseExec.wire,baseTarget]
  rw [ordinary,op]
  let start := {st with code:=[y,shift,out]}
  simp only [ReleaseMachine.joinBits,Bool.false_eq_true,if_false,readValue,CSource.ReleaseEffects.operand_eq,ReleaseWords.operand,CSource.ReleaseEffects.choose_eq,effects,bind,StateT.bind]
  change FramedPolicy.finish ((ReleaseMachine.source os.head? x start).bind _)=_
  cases got : ReleaseMachine.source os.head? x start with
  | none => rfl
  | some a =>
    obtain ⟨av,t⟩ := a
    have result := sourceResult start fits os.head? x av t got
    have code : t.code=[y,shift,out] := congrArg State.code result.2
    let mid := {t with code:=[shift,out]}
    have tfit : StoreFrame.fits bs cs mid := by change StoreFrame.fits bs cs t;rw [result.2];exact fits
    simp only [Option.bind_some,StateT.bind,codeByte,code,bind,pure]
    change FramedPolicy.finish ((ReleaseMachine.source os.head? y mid).bind _)=_
    cases got2 : ReleaseMachine.source os.head? y mid with
    | none => rfl
    | some b =>
      obtain ⟨bv,u⟩ := b
      have endcode : u.code=[shift,out] := congrArg State.code (sourceResult mid tfit os.head? y bv u got2).2
      have lifted {α} (v : Option α) (s : State) : (liftM v : Op α) s=v.map (fun a => (a,s)) := by cases v <;>rfl
      simp only [Option.bind_some,StateT.bind,bind,codeByte,endcode,pure,lifted,joinResult_eq]
      cases joinResult av bv shift.toNat out.toNat with
      | none => rfl
      | some v =>
        change FramedPolicy.finish (ReleaseMachine.write (h.toNat%16) v {u with code:=[]})=_
        simp only [FramedPolicy.finish,bind,guard,pure,WalkPayload.frameResult,List.isEmpty_nil,if_true,Option.bind_some,Option.map_some]
        have eq := WalkPayload.frameResult (h.toNat%16) v {u with code:=[]}
        exact eq.trans (bind_pure_comp (m:=Option) Prod.snd _)

end RegScript.NanoBase.WalkFields
