import ExecPolicyScriptDecodeLoop

/-! Read the sign at the last mapped byte and cap the loop at eight
  digits, keeping the sign-only ninth byte out of the accumulator. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 160000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

structure Args (v w : Registers) (p len dst : Nat) : Prop where
  regs : Preserved v w
  ptr : w 10 = p
  size : w 11 = len
  output : w 12 = dst

theorem lastByte (span : SourceOp.Borrow domain m p (xs ++ [top])) :
    Mapped domain 1 (p+xs.length) ∧ readLE m 1 (p+xs.length) = top.toNat := by
  constructor
  · intro k lo hi
    exact span.mapped k (by omega) (by rw [List.length_append,List.length_singleton]; omega)
  exact span.bytes xs.length top (by rw [List.getElem?_append_right (by omega), Nat.sub_self]; rfl)

private theorem setupFields (op : Alu) (w : Registers) :
    let t := setup op w
    Preserved w t ∧ t 10 = w 10 ∧ t 11 = op.plus (w 11) (2^64-1) ∧ t 12 = w 12 ∧
    t 13 = op.plus 0 0 ∧ t 14 = op.ltU (op.signedKey (w 14)) (op.signedKey 0) ∧
    t 15 = op.plus 0 0 ∧ t 16 = op.plus (w 10) (w 13) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold setup
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem prepared (args : Args v w p (xs.length+1) dst)
    (count : w 13 = min (xs.length+1) 8) (sign : w 14 = rv.signed 8 top.toNat)
    (room : p+(xs.length+1) < 2^64) :
    Loop v (setup rv w) dst p (min (xs.length+1) 8) xs.length 0 0 (decide (128 ≤ top)) := by
  obtain ⟨held,ptr,len,out,zero,flag,shift,stop⟩ := setupFields rv w
  refine ⟨args.regs.trans held,ptr.trans args.ptr,?_,out.trans args.output,
    zero,?_,shift,?_,by decide⟩
  · rw [len,args.size]
    simp only [rv, add]
    omega
  · rw [flag,sign]
    exact (digit.mask top).2.2.2
  rw [stop,args.ptr,count]
  exact Nat.mod_eq_of_lt (by omega)

private theorem Code.start (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+18) w m)
    (caller : Caller v pc) (room : dst+8 < 2^64) (args : Args v w p (xs.length+1) dst)
    (count : w 13 = min (xs.length+1) 8) (sign : w 14 = rv.signed 8 top.toNat)
    (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (bound : xs.length ≤ 8) (valid : xs.length < 8 ∨ top%128 = 0) :
    Result text domain s v m pc dst (decodeBits (xs ++ [top])) := by
  have fit := span.room
  rw [List.length_append,List.length_singleton] at fit
  have enter := hit.then_tail image (by decide) (code.init rv w)
  have st := prepared (top := top) (xs := xs) args count sign fit
  rw [decode_last xs top bound, if_pos valid]
  have digits : min (xs.length+1) 8 = xs.length+1 ∨
      (min (xs.length+1) 8 = xs.length ∧ top%128 = 0) := by
    by_cases short : xs.length < 8
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,valid.resolve_left short⟩
  simpa only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] using
    code.loop image enter caller room span st digits (by omega) (by omega)

theorem Code.readSign (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+13) w m)
    (caller : Caller v pc) (room : dst+8 < 2^64) (args : Args v w p (xs.length+1) dst)
    (len : w 13 = xs.length+1) (span : SourceOp.Borrow domain m p (xs ++ [top]))
    (bound : xs.length ≤ 8) (valid : xs.length < 8 ∨ top%128 = 0) :
    Result text domain s v m pc dst (decodeBits (xs ++ [top])) := by
  have fit := span.room
  rw [List.length_append,List.length_singleton] at fit
  let endPtr := rv.plus (w 10) (w 11)
  have addr : rv.plus endPtr (2^64-1) = p+xs.length := by
    unfold endPtr
    rw [args.ptr,args.size, show rv.plus p (xs.length+1) = p+(xs.length+1)
      from Nat.mod_eq_of_lt fit]
    simp only [rv,add]
    omega
  let u := put (put (put w 14 endPtr) 14 (rv.signed 8 top.toNat)) 15 8
  have next : Link.AtPC text domain s (fuel+4)
      (if xs.length+1 < 8 then site+18 else site+17) u m := by
    apply hit.then_segment image (by decide)
    rw [code.sign]
    dsimp only
    rw [show rv.plus (rv.plus (w 10) (w 11)) (2^64-1) = _ from addr]
    obtain ⟨mapped,byte⟩ := lastByte span
    refine Link.Reaches.load mapped byte ?_
    change Link.Reaches _ (if w 13 < 8 then .tail (address (site+18)) u
      else .tail (address (site+17)) u) _ _
    rw [len]
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Preserved v u := by
    unfold u
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact args.regs
  by_cases small : xs.length+1 < 8
  · rw [if_pos small] at next
    exact code.start (top := top) (xs := xs) image next caller room ⟨kept,args.ptr,args.size,args.output⟩
      (len.trans (by omega)) rfl span bound valid
  rw [if_neg small] at next
  exact code.start (top := top) (xs := xs) image (next.then_tail image (by decide) (code.cap rv u)) caller room
    ⟨kept.trans (.put_reg _ _ _ rfl),args.ptr,args.size,args.output⟩
    (show 8 = min (xs.length+1) 8 by omega) rfl span bound valid

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
