import ExecHashHeader
import ExecHashIndex

/-! The CHAIN handler reads two spans, then saves stop and the packed
  widths before checking the index. A wide index skips rs_segments. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc site start fuel byte operand segments p len : Nat} {xs tail : Bytes}
  {stop packed : UInt8}

structure ReadCheck (code : List Insn) (site exit : Nat) : Prop where
  test : ∀ w, runSegment code rv 1 site w =
    if w 10 = 0 then .tail (address exit) w else .tail (address (site+1)) w

theorem ReadCheck.reject (code : ReadCheck (loadLinked text 0) site (start+288))
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m) (active : Active domain v w pc m)
    (failed : w 10 = 0) : PolicyOp.Answer text domain s v pc m false := by
  have check := code.test w
  rw [if_pos failed] at check
  exact active.toFrame.answer layout image (hit.then_tail image (by decide) check) failed

theorem ReadCheck.pass {exit : Nat} (code : ReadCheck (loadLinked text 0) site exit)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m) (ok : w 10 = 1) :
    Link.AtPC text domain s (fuel+1) (site+1) w m := by
  have check := code.test w
  rw [ok, if_neg (by decide)] at check
  exact hit.then_tail image (by decide) check

def chainSegmentRegs (op : Alu) (w : Registers) :=
  let t := put (put w 12 (op.plus (w 2) 184)) 13 (op.plus (w 2) 136)
  put (put t 10 (op.plus (w 9) 0)) 11 (op.plus (w 18) 0)

structure ChainReadCode (code : List Insn) (start byte operand segments : Nat) : Prop where
  firstCheck : ReadCheck code (start+115) (start+288)
  secondCall : OperandCall code (start+116) 1208 operand
  secondCheck : ReadCheck code (start+121) (start+288)
  stopCall : BaseOp.ByteCall code (start+122) 120 byte
  stopCheck : ReadCheck code (start+126) (start+288)
  packedCall : BaseOp.ByteCall code (start+127) 104 byte
  packedCheck : ReadCheck code (start+131) (start+288)
  index : IndexCode code (start+132) 1208 (start+287)
  setup : ∀ op w, runSegment code op 4 (start+144) w =
    .tail (address (start+148)) (chainSegmentRegs op w)
  call : Replay.callTarget code (start+148) = some (address segments)

def chainRAM (v : Registers) (len : Nat) (stop packed : UInt8) (tail : Bytes) (m : RAM) :=
  byteRAM v 104 len packed tail (byteRAM v 120 len stop (packed::tail) m)

theorem chainRAM.keep {i : Nat} (low : i ≠ base v+104) (high : i ≠ base v+120)
    (rd : i < v 11+16 ∨ v 11+24 ≤ i) : chainRAM v len stop packed tail m i = m i :=
  (byteRAM.keep low rd).trans (byteRAM.keep high rd)

theorem ChainReadCode.second (code : ChainReadCode (loadLinked text 0) start byte operand segments)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+121) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+1208 ∧ Link.AtPC text domain s n operand u m :=
  code.secondCall.enter image (code.firstCheck.pass image hit ok) active (by decide)

theorem ChainReadCode.fields (code : ChainReadCode (loadLinked text 0) start byte operand segments)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel (start+121) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (stop::packed::tail)) :
    let a := chainRAM v len stop packed tail m
    ∃ n u, Active domain v u pc a ∧ readLE a 1 (base v+120) = stop.toNat ∧
      readLE a 1 (base v+104) = packed.toNat ∧ OperandReader (v 11) p len a tail ∧
      Link.AtPC text domain s n (start+132) u a := by
  have image := leaf.toImage
  have first := code.secondCheck.pass image hit ok
  obtain ⟨_, _, call, link, rd, dst, _, entry⟩ := active.enterByte code.stopCall image first (by decide)
  obtain ⟨_, back, good, saved, next, _, resume⟩ :=
    call.readByte leaf entry link rd dst (by decide) above separate mapped wire input
  have second := code.stopCheck.pass image resume good
  obtain ⟨_, _, call', link', rd', dst', _, entry'⟩ :=
    back.enterByte code.packedCall image second (by decide)
  obtain ⟨_, back', good', saved', next', _, resume'⟩ :=
    call'.readByte leaf entry' link' rd' dst' (by decide) above separate mapped wire next
  have := active.stack.top
  exact ⟨_, _, back',
    (read_same _ _ (fun i lo hi => byteRAM.keep (by omega) (by omega))).trans saved,
    saved', next', code.packedCheck.pass image resume' good'⟩

theorem ChainReadCode.enter (code : ChainReadCode (loadLinked text 0) start byte operand segments)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+132) w m) (active : Active domain v w pc m)
    (ptr : readLE m 8 (base v+1208) = p) (size : readLE m 8 (base v+1216) = xs.length)
    (value : SourceOp.Borrow domain m p xs) :
    if xs.length ≤ 8 then
      ∃ n u, Active domain v u pc m ∧ u 1 = address (start+150) ∧ u 10 = v 10 ∧
        u 11 = v 11 ∧ u 12 = base v+184 ∧ u 13 = base v+136 ∧ u 19 = VM.unsigned xs ∧
        Link.AtPC text domain s n segments u m
    else PolicyOp.Answer text domain s v pc m false := by
  have index := code.index.run layout image hit active (by decide) ptr size value
  split <;> rename_i bound
  case isFalse =>
    rw [if_neg bound] at index
    exact index
  rw [if_pos bound] at index
  obtain ⟨_, r, current, word, next⟩ := index
  have setup := next.then_tail image (by decide) (code.setup rv r)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := current.stack.top
  have := current.stack.fits 2
  have ptrAt (i : Nat) (small : i ≤ 184) : rv.plus (r 2) i = base v + i := by
    rw [current.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, put (chainSegmentRegs rv r) 1 (address (start+150)), ?_, rfl, ?_, ?_,
    ptrAt 184 (by decide), ptrAt 136 (by decide), word, call⟩
  · unfold chainSegmentRegs
    iterate 5 refine Active.put ?_ _ _ (by decide)
    exact current
  · exact (congrArg (rv.plus · 0) current.machine).trans (Nat.mod_eq_of_lt (current.stack.fits 10))
  exact (congrArg (rv.plus · 0) current.reader).trans (Nat.mod_eq_of_lt (current.stack.fits 11))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
