import ExecPolicyByteBinaryRead
import ExecPolicyBytePrefix

/-! The loop invariant tracks the original source spans, the
  output address and the end of the common prefix. All loop writes target
  volatile registers, preserving the original policy frame. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

structure BinaryLoop (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (i j : Nat) (xs ys : Bytes) (k : Nat) : Prop extends Ready domain v w pc m i j xs ys where
  common : w 12 = min xs.length ys.length
  leftPtr : k < xs.length → w 14 = i+k
  rightPtr : k < ys.length → w 15 = j+k
  writePtr : w 16 = base v+16+k
  endPtr : w 17 = base v+16+min xs.length ys.length

theorem BinaryPath.start (code : BinaryPath (loadLinked text 0) policy kind)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + binaryEntry kind + 1) w m)
    (ready : Ready domain v w pc m i j xs ys) :
    Link.AtPC text domain s (fuel+4) (policy + binaryEntry kind + 5) (binaryStart rv w i j) m := by
  have := ready.stack.top
  have := ready.stack.fits 2
  apply hit.then_segment image (by decide)
  rw [code.init, ready.sp,
    show rv.plus (base v) 576 = base v+576 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun p lo hi => ready.stack.mapped p (by omega) (by omega))
    ready.first.pointer ?_
  exact Link.Reaches.load (fun p lo hi => ready.stack.mapped p (by omega) (by omega))
    ready.second.pointer (Link.Reaches.tail _ _ _ _)

theorem Ready.start (ready : Ready domain v w pc m i j xs ys)
    (common : w 12 = min xs.length ys.length) :
    BinaryLoop domain v (binaryStart rv w i j) pc m i j xs ys 0 := by
  have held (op : Alu) : Preserved w (binaryStart op w i j) := by
    unfold binaryStart
    iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := ready.stack.top
  have := ready.stack.fits 2
  have := ready.bound
  have ptr : rv.plus (w 2) 16 = base v+16 := by
    rw [ready.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨ready.keep (held rv) rfl rfl rfl, common, fun _ => rfl, fun _ => rfl, ptr, ?_⟩
  change rv.plus (rv.plus (w 2) 16) (w 12) = _
  rw [ptr, common]
  exact Nat.mod_eq_of_lt (by omega)

private theorem liveNext {p : Nat} (span : SourceOp.Borrow domain m i xs)
    (ptr : k < xs.length → p = i+k) (live : k+1 < xs.length) :
    rv.plus p 1 = i+(k+1) := by
  have := span.room
  rw [ptr (by omega), ← Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

theorem BinaryLoop.next (loop : BinaryLoop domain v w pc m i j xs ys k)
    (live : k < min xs.length ys.length) (x y out : UInt8) :
    BinaryLoop domain v (binaryNext rv w x.toNat y.toNat out.toNat) pc m i j xs ys (k+1) := by
  have held (op : Alu) : Preserved w (binaryNext op w x.toNat y.toNat out.toNat) := by
    unfold binaryNext
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  have := loop.stack.top
  have := loop.stack.fits 2
  have := loop.bound
  refine ⟨loop.toReady.keep (held rv) rfl rfl rfl, loop.common,
    fun h => liveNext loop.first.value loop.leftPtr h,
    fun h => liveNext loop.second.value loop.rightPtr h, ?_, loop.endPtr⟩
  change rv.plus (w 16) 1 = _
  rw [loop.writePtr, ← Nat.add_assoc]
  exact Nat.mod_eq_of_lt (by omega)

private theorem combine_byte (binary : kind.binary = true) (x y : UInt8) :
    combine kind rv x.toNat y.toNat = (byteAt kind.code x y).toNat := by
  cases kind with
  | invert | reverse => contradiction
  | xor =>
    change rv.xor y.toNat x.toNat = (x ^^^ y).toNat
    rw [UInt8.toNat_xor]
    exact Nat.xor_comm _ _
  | and =>
    change rv.mask y.toNat x.toNat = (x &&& y).toNat
    rw [UInt8.toNat_and]
    exact Nat.and_comm _ _
  | or =>
    change rv.join y.toNat x.toNat = (x ||| y).toNat
    rw [UInt8.toNat_or]
    exact Nat.or_comm _ _

theorem BinaryPath.advance (path : BinaryPath (loadLinked text 0) policy kind)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (policy + binaryEntry kind + 5) w a)
    (loop : BinaryLoop domain v w pc m i j xs ys k)
    (pre : Prefix v m a (kind.output xs ys) k)
    (binary : kind.binary = true) (live : k < min xs.length ys.length) :
    ∃ n t z, BinaryLoop domain v t pc m i j xs ys (k+1) ∧
      Prefix v m z (kind.output xs ys) (k+1) ∧
      Link.AtPC text domain s n
        (if k+1 = min xs.length ys.length then policy + binaryEntry kind + 13
         else policy + binaryEntry kind + 5) t z := by
  have hx : k < xs.length := by omega
  have hy : k < ys.length := by omega
  let x := xs[k]
  let y := ys[k]
  let b := byteAt kind.code x y
  have lx := List.getElem?_eq_getElem hx
  have ly := List.getElem?_eq_getElem hy
  have expected : (kind.output xs ys)[k]? = some b := by
    have direct : kind ≠ .reverse := by rintro rfl; contradiction
    rw [output_byte kind xs ys k (by rw [output_length, if_pos binary]; omega),
      if_neg direct, lx, ly, Option.getD_some, Option.getD_some]
  have next := loop.next live x y b
  have := loop.stack.top
  have := loop.stack.fits 2
  have := loop.bound
  have left := pre.keep loop.first.value loop.leftSafe
  have right := pre.keep loop.second.value loop.rightSafe
  have := left.room
  have := right.room
  refine ⟨fuel+8, _, _, next, pre.step (by omega) expected, hit.then_segment image (by decide) ?_⟩
  rw [path.step, loop.leftPtr hx, loop.rightPtr hy, loop.writePtr,
    show rv.plus (i+k) 0 = i+k from Nat.mod_eq_of_lt (by omega),
    show rv.plus (j+k) 0 = j+k from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v+16+k) 0 = base v+16+k from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun p lo hi => left.mapped p (by omega) (by omega))
    (left.bytes k _ lx) ?_
  refine Link.Reaches.load (fun p lo hi => right.mapped p (by omega) (by omega))
    (right.bytes k _ ly) ?_
  dsimp only
  rw [combine_byte binary x y]
  refine Link.Reaches.store (show rv.byte b.toNat = b.toNat from Nat.mod_eq_of_lt b.toNat_lt) ?_
  rw [next.writePtr, loop.endPtr]
  by_cases last : k+1 = min xs.length ys.length
  · rw [if_neg (by omega), if_pos last]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (by omega), if_neg last]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
