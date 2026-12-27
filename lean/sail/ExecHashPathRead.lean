import ExecHashChainRead

/-! PATH and CHAIN share the first two operand calls. PATH decodes the
  index before reading the three immediate bytes, keeping it in s3
  through each rs_byte call. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc site start fuel byte operand len slot index p : Nat} {xs tail : Bytes}
  {b mode packed sel : UInt8}

structure PathReadCode (code : List Insn) (start byte operand : Nat) : Prop where
  firstCheck : ReadCheck code (start+57) (start+288)
  secondCall : OperandCall code (start+58) 136 operand
  secondCheck : ReadCheck code (start+63) (start+288)
  index : IndexCode code (start+64) 136 (start+287)
  modeCall : BaseOp.ByteCall code (start+76) 103 byte
  modeCheck : ReadCheck code (start+80) (start+288)
  packedCall : BaseOp.ByteCall code (start+81) 102 byte
  packedCheck : ReadCheck code (start+85) (start+288)
  selCall : BaseOp.ByteCall code (start+86) 101 byte
  selCheck : ReadCheck code (start+90) (start+288)

def pathRAM (v : Registers) (len : Nat) (mode packed sel : UInt8) (tail : Bytes) (m : RAM) :=
  byteRAM v 101 len sel tail (byteRAM v 102 len packed (sel::tail)
    (byteRAM v 103 len mode (packed::sel::tail) m))

theorem pathRAM.keep {j : Nat} (slots : j < base v+101 ∨ base v+104 ≤ j)
    (rd : j < v 11+16 ∨ v 11+24 ≤ j) :
    pathRAM v len mode packed sel tail m j = m j :=
  (byteRAM.keep (by omega) rd).trans ((byteRAM.keep (by omega) rd).trans (byteRAM.keep (by omega) rd))

theorem pathRAM.writes : HeaderWrites v (pathRAM v len mode packed sel tail m) m :=
  fun _ area => pathRAM.keep (by omega)

theorem PathReadCode.second (code : PathReadCode (loadLinked text 0) start byte operand)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+57) w m)
    (active : Active domain v w pc m) (ok : w 10 = 1) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+63) ∧ u 10 = v 10 ∧
      u 11 = v 11 ∧ u 12 = base v+136 ∧ Link.AtPC text domain s n operand u m :=
  code.secondCall.enter image (code.firstCheck.pass image hit ok) active (by decide)

theorem PathReadCode.readIndex (code : PathReadCode (loadLinked text 0) start byte operand)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+63) w m) (active : Active domain v w pc m)
    (ok : w 10 = 1) (ptr : readLE m 8 (base v+136) = p)
    (size : readLE m 8 (base v+144) = xs.length) (value : SourceOp.Borrow domain m p xs) :
    if xs.length ≤ 8 then
      ∃ n u, Active domain v u pc m ∧ u 19 = VM.unsigned xs ∧
        Link.AtPC text domain s n (start+76) u m
    else PolicyOp.Answer text domain s v pc m false :=
  code.index.run layout image (code.secondCheck.pass image hit ok) active (by decide) ptr size value

private theorem pathByte (code : BaseOp.ByteCall (loadLinked text 0) site slot byte)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel site w m)
    (active : Active domain v w pc m) (idx : w 19 = index) (inside : slot < 1224)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (b::tail)) :
    let a := byteRAM v slot len b tail m
    ∃ u, Active domain v u pc a ∧ u 19 = index ∧ u 10 = 1 ∧
      readLE a 1 (base v+slot) = b.toNat ∧ OperandReader (v 11) p len a tail ∧
      Link.AtPC text domain s (fuel+2+2+12) (site+4) u a := by
  have image := leaf.toImage
  have setup := hit.then_tail image (by decide) (code.setup rv w)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.call _)
  have := active.stack.top
  have := active.stack.fits 2
  have dst : rv.plus (w 2) slot = base v+slot := by
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have rd : rv.plus (w 18) 0 = v 11 := by
    rw [active.reader]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  rw [dst,rd] at call
  let t := put (put (put w 11 (base v+slot)) 10 (v 11)) 1 (address (site+4))
  have frame : Active domain v t pc m := by
    unfold t
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact active
  obtain ⟨_,steps,ready,ram⟩ := call
  obtain ⟨u,held,ok,done,more,back⟩ :=
    verifier_byte (v := t) leaf ready ram (pc := site+4) rfl mapped (fun _ => wire)
      (bs := b::tail) input (show base v+slot < 2^64 by omega)
  refine ⟨u, frame.keep held ?_, (held 19 rfl).trans idx, ok, read_store _ _ _ _ b.toNat_lt,
    input.byte _ (by omega) (by omega), done, steps.append more, back⟩
  exact fun j lo hi => byteRAM.keep (by omega) (by omega)

theorem PathReadCode.fields (code : PathReadCode (loadLinked text 0) start byte operand)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel (start+76) w m)
    (active : Active domain v w pc m) (idx : w 19 = index)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (mode::packed::sel::tail)) :
    let a := pathRAM v len mode packed sel tail m
    ∃ n u, Active domain v u pc a ∧ u 19 = index ∧
      readLE a 1 (base v+103) = mode.toNat ∧ readLE a 1 (base v+102) = packed.toNat ∧
      readLE a 1 (base v+101) = sel.toNat ∧ OperandReader (v 11) p len a tail ∧
      Link.AtPC text domain s n (start+91) u a := by
  have image := leaf.toImage
  obtain ⟨_, a, i, ok, x, rd, step⟩ :=
    pathByte code.modeCall leaf hit active idx (by decide) above separate mapped wire input
  obtain ⟨_, b, j, ok', y, rd', step'⟩ := pathByte code.packedCall leaf
    (code.modeCheck.pass image step ok) a i (by decide) above separate mapped wire rd
  obtain ⟨_, c, k, done, z, rest, last⟩ := pathByte code.selCall leaf
    (code.packedCheck.pass image step' ok') b j (by decide) above separate mapped wire rd'
  have := active.stack.top
  refine ⟨_, _, c, k, ?_, ?_, z, rest, code.selCheck.pass image last done⟩
  · exact (read_same _ _ (fun q lo hi =>
      (byteRAM.keep (by omega) (by omega)).trans (byteRAM.keep (by omega) (by omega)))).trans x
  exact (read_same _ _ (fun q lo hi => byteRAM.keep (by omega) (by omega))).trans y

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
