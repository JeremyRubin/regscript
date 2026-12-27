import ExecPolicyByteBinaryRead

/-! The loop invariant tracks the original source spans, the
  output address and the remaining count. All loop writes target
  volatile registers, preserving the original policy frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 130000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

structure BinaryLoop (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (i j : Nat) (xs ys : Bytes) (k : Nat) : Prop extends Ready domain v w pc m i j xs ys where
  maskTag : w 5 = 38
  count : w 6 = max xs.length ys.length - k
  index : w 12 = k
  leftPtr : k < xs.length → w 14 = i+k
  rightPtr : k < ys.length → w 15 = j+k
  writePtr : w 16 = base v+16+k
  joinTag : w 17 = 39

theorem BinaryCode.start (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+589) w m)
    (ready : Ready domain v w pc m i j xs ys) :
    Link.AtPC text domain s (fuel+8) (policy+605) (binaryStart rv w i j) m := by
  have := ready.stack.top
  have := ready.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.init, ready.sp,
    show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 544 = base v+544 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun p lo hi => ready.stack.mapped p (by omega) (by omega))
    ready.first.pointer ?_
  exact Link.Reaches.load (fun p lo hi => ready.stack.mapped p (by omega) (by omega))
    ready.second.pointer (Link.Reaches.tail _ _ _ _)

private theorem Ready.keep {t : Registers} (ready : Ready domain v w pc m i j xs ys)
    (held : Preserved w t) (right : t 10 = w 10) (left : t 11 = w 11) (len : t 13 = w 13) :
    Ready domain v t pc m i j xs ys :=
  ⟨ready.toActive.keep held (fun _ _ _ => rfl), ready.first, ready.second,
    ready.leftSafe, ready.rightSafe, right.trans ready.rightSize, left.trans ready.leftSize,
    len.trans ready.size, ready.bound⟩

theorem Ready.start (ready : Ready domain v w pc m i j xs ys) :
    BinaryLoop domain v (binaryStart rv w i j) pc m i j xs ys 0 := by
  have held (op : Alu) : Preserved w (binaryStart op w i j) := by
    unfold binaryStart
    iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := ready.stack.top
  have := ready.stack.fits 2
  have := ready.bound
  have count (op : Alu) : binaryStart op w i j 6 = op.plus (w 13) 0 := rfl
  have writePtr (op : Alu) : binaryStart op w i j 16 = op.plus (w 2) 16 := rfl
  refine ⟨ready.keep (held rv) rfl rfl rfl, rfl, (count rv).trans ?_, rfl,
    fun _ => rfl, fun _ => rfl, (writePtr rv).trans ?_, rfl⟩
  · rw [ready.size]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ready.sp]
  exact Nat.mod_eq_of_lt (by omega)

private theorem liveNext {p : Nat} (span : SourceOp.Borrow domain m i xs)
    (ptr : k < xs.length → p = i+k) (live : k+1 < xs.length) :
    rv.plus p 1 = i+(k+1) := by
  have := span.room
  rw [ptr (by omega), ← Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

theorem BinaryLoop.next (loop : BinaryLoop domain v w pc m i j xs ys k)
    (live : k < max xs.length ys.length) (x y out : UInt8) :
    BinaryLoop domain v (binaryNext rv (binaryBytes w x y out)) pc m i j xs ys (k+1) := by
  have held (op : Alu) : Preserved w (binaryNext op (binaryBytes w x y out)) := by
    unfold binaryNext binaryBytes
    iterate 7 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := loop.stack.top
  have := loop.stack.fits 2
  have := loop.bound
  have fields (op : Alu) :
      let t := binaryNext op (binaryBytes w x y out)
      t 6 = op.plus (w 6) (2^64-1) ∧ t 12 = op.plus (w 12) 1 ∧
      t 14 = op.plus (w 14) 1 ∧ t 15 = op.plus (w 15) 1 ∧ t 16 = op.plus (w 16) 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨count, index, first, second, ptr⟩ := fields rv
  refine ⟨loop.toReady.keep (held rv) rfl rfl rfl, loop.maskTag,
    count.trans ?_, index.trans ?_,
    fun h => first.trans (liveNext loop.first.value loop.leftPtr h),
    fun h => second.trans (liveNext loop.second.value loop.rightPtr h),
    ptr.trans ?_, loop.joinTag⟩
  · rw [loop.count]
    change (max xs.length ys.length - k + (2^64-1)) % 2^64 = _
    omega
  · rw [loop.index]
    exact Nat.mod_eq_of_lt (by omega)
  rw [loop.writePtr, ← Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
