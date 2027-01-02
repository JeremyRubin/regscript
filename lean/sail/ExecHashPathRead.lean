import ExecHashChainRead

/-! PATH consumes its whole header before resolving either source.
    The packed form splits its second byte into an index and a node. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte source p len : Nat} {xs tail : Bytes}
  {tag pair mode packed : UInt8}

/-- Keep the branch comparisons in terms of their operands. Reducing
    register reads through the full RV arithmetic here is expensive. -/
structure PathTagCode (code : List Insn) (start byte : Nat) : Prop where
  tag : ∀ op w, runSegment code op 2 (start+72) w =
    .read 1 (op.plus (w 2) 109) fun tag =>
      let t := put w 10 (op.signed 8 tag)
      if op.signedKey (op.signed 8 tag) < op.signedKey 0 then .tail (address (start+193)) t
      else .tail (address (start+74)) t
  lastCall : BaseOp.ByteCall code (start+74) 110 byte
  lastCheck : ReadCheck code (start+78) (start+401)
  index : ∀ op w, runSegment code op 3 (start+79) w =
    .read 1 (op.plus (w 2) 108) fun ix =>
      let t := put (put w 10 ix) 11 (op.plus 0 14)
      if op.plus 0 14 < ix then .tail (address (start+201)) t else .tail (address (start+82)) t
  check : ∀ op w, runSegment code op 4 (start+82) w =
    .read 1 (op.plus (w 2) 110) fun sel =>
      let t := put (put (put w 10 sel) 10 (op.plus sel (2^64-255))) 11 (op.plus 0 (2^64-240))
      if op.plus sel (2^64-255) < op.plus 0 (2^64-240)
      then .tail (address (start+400)) t else .tail (address (start+86)) t
  ok : ∀ w, runSegment code rv 1 (start+86) w = .tail (address (start+201)) w
  pair : ∀ op w, runSegment code op 4 (start+193) w =
    .read 1 (op.plus (w 2) 108) fun pair =>
      let t := put (put (put w 10 pair) 11 (op.mask pair 15)) 12 (op.plus 0 15)
      if op.mask pair 15 ≠ op.plus 0 15
      then .tail (address (start+198)) t else .tail (address (start+197)) t
  witness : ∀ op w, runSegment code op 1 (start+197) w =
    .tail (address (start+198)) (put w 11 (op.plus 0 255))
  store : ∀ op w, runSegment code op 3 (start+198) w =
    let ix := op.right (w 10) 4
    .write 1 (op.plus (w 2) 110) (op.byte (w 11)) <|
    .write 1 (op.plus (w 2) 108) (op.byte ix) <|
    .tail (address (start+201)) (put w 10 ix)

structure PathReadCode (code : List Insn) (start byte source : Nat) : Prop where
  firstCheck : ReadCheck code (start+56) (start+401)
  secondCall : BaseOp.ByteCall code (start+57) 108 byte
  secondCheck : ReadCheck code (start+61) (start+401)
  modeCall : BaseOp.ByteCall code (start+62) 167 byte
  modeCheck : ReadCheck code (start+66) (start+401)
  packedCall : BaseOp.ByteCall code (start+67) 111 byte
  packedCheck : ReadCheck code (start+71) (start+401)
  tag : PathTagCode code start byte
  preSetup : ∀ op w, runSegment code op 4 (start+201) w =
    .read 1 (op.plus (w 2) 109) fun sel =>
      let t := put (put w 10 sel) 11 (op.mask sel 127)
      .tail (address (start+205)) (put (put t 12 (op.plus (w 2) 1224)) 10 (op.plus (w 9) 0))
  preCall : Replay.callTarget code (start+205) = some (address source)
  preCheck : ReadCheck code (start+207) (start+401)
  ixSetup : ∀ op w, runSegment code op 3 (start+208) w =
    .read 1 (op.plus (w 2) 108) fun sel =>
      let t := put (put w 11 sel) 12 (op.plus (w 2) 144)
      .tail (address (start+211)) (put t 10 (op.plus (w 9) 0))
  ixCall : Replay.callTarget code (start+211) = some (address source)
  ixCheck : ReadCheck code (start+213) (start+401)
  index : IndexCode code (start+214) 144 (start+400)

theorem PathReadCode.fields (code : PathReadCode (loadLinked text 0) start byte source)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel byte w m)
    (active : Active domain v w pc m) (link : w 1 = address (start+56))
    (rd : w 10 = v 11) (dst : w 11 = base v+109)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (tag::pair::mode::packed::tail)) :
    ∃ n u a, Active domain v u pc a ∧ HeaderWrites v a m ∧
      readLE a 1 (base v+109) = tag.toNat ∧ readLE a 1 (base v+108) = pair.toNat ∧
      readLE a 1 (base v+167) = mode.toNat ∧ readLE a 1 (base v+111) = packed.toNat ∧
      OperandReader (v 11) p len a tail ∧ Link.AtPC text domain s n (start+72) u a := by
  have image := leaf.toImage
  obtain ⟨_, back, ok, tagSlot, rest, _, resume⟩ :=
    active.readByte leaf hit link rd dst (by decide) above separate mapped wire input
  obtain ⟨_, _, c, l, r, d, _, e⟩ :=
    back.enterByte code.secondCall image (code.firstCheck.pass image resume ok) (by decide)
  obtain ⟨_, back', ok', pairSlot, rest', _, resume'⟩ :=
    c.readByte leaf e l r d (by decide) above separate mapped wire rest
  obtain ⟨_, _, c', l', r', d', _, e'⟩ :=
    back'.enterByte code.modeCall image (code.secondCheck.pass image resume' ok') (by decide)
  obtain ⟨_, back'', ok'', modeSlot, rest'', _, resume''⟩ :=
    c'.readByte leaf e' l' r' d' (by decide) above separate mapped wire rest'
  obtain ⟨_, _, c₃, l₃, r₃, d₃, _, e₃⟩ :=
    back''.enterByte code.packedCall image (code.modeCheck.pass image resume'' ok'') (by decide)
  obtain ⟨_, last, good, field, next, _, done⟩ :=
    c₃.readByte leaf e₃ l₃ r₃ d₃ (by decide) above separate mapped wire rest''
  have := active.stack.top
  refine ⟨_, _, _, last, ?_, ?_, ?_, ?_, field, next, code.packedCheck.pass image done good⟩
  · exact (byteRAM.writes (by decide)).trans ((byteRAM.writes (by decide)).trans
      ((byteRAM.writes (by decide)).trans (byteRAM.writes (by decide))))
  · refine (read_same _ _ ?_).trans tagSlot
    intro i lo hi
    exact (byteRAM.keep (by omega) (by omega)).trans
      ((byteRAM.keep (by omega) (by omega)).trans (byteRAM.keep (by omega) (by omega)))
  · refine (read_same _ _ ?_).trans pairSlot
    intro i lo hi
    exact (byteRAM.keep (by omega) (by omega)).trans (byteRAM.keep (by omega) (by omega))
  refine (read_same _ _ ?_).trans modeSlot
  intro i lo hi
  exact byteRAM.keep (by omega) (by omega)

theorem PathReadCode.loadPrefix {f : PathFields}
    (code : PathReadCode (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+201) w m)
    (live : Active domain v w pc m) (tag : readLE m 1 (base v+109) = f.tag.toNat) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+207) ∧ u 10 = v 10 ∧
      u 11 = f.pre.toNat ∧ u 12 = base v+1224 ∧ Link.AtPC text domain s n source u m := by
  let r := put (put w 10 f.tag.toNat) 11 (rv.mask f.tag.toNat 127)
  let t := put (put r 12 (rv.plus (w 2) 1224)) 10 (rv.plus (w 9) 0)
  have setup : Link.AtPC text domain s (fuel+4) (start+205) t m := by
    apply hit.then_segment image (by decide)
    rw [code.preSetup,live.slot 109 (by decide)]
    have := live.stack.top
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
      tag (Link.Reaches.tail _ _ _ _)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.preCall _)
  have pre : rv.mask f.tag.toNat 127 = f.pre.toNat := by
    rw [PathFields.pre, UInt8.toNat_mod]
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  refine ⟨_,_,?_,rfl,live.machineAddr,pre,live.slot 1224 (by decide),call⟩
  unfold t r
  iterate 5 refine Active.put ?_ _ _ (by decide)
  exact live

theorem PathReadCode.second {sel : UInt8}
    (code : PathReadCode (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+207) w m)
    (live : Active domain v w pc m) (ok : w 10 = 1)
    (index : readLE m 1 (base v+108) = sel.toNat) :
    ∃ n u, Active domain v u pc m ∧ u 1 = address (start+213) ∧ u 10 = v 10 ∧
      u 11 = sel.toNat ∧ u 12 = base v+144 ∧ Link.AtPC text domain s n source u m := by
  let t := put (put (put w 11 sel.toNat) 12 (rv.plus (w 2) 144)) 10 (rv.plus (w 9) 0)
  have setup : Link.AtPC text domain s (fuel+1+3) (start+211) t m := by
    apply (code.preCheck.pass image hit ok).then_segment image (by decide)
    rw [code.ixSetup,live.slot 108 (by decide)]
    have := live.stack.top
    exact Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
      index (Link.Reaches.tail _ _ _ _)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.ixCall _)
  refine ⟨_,_,?_,rfl,live.machineAddr,rfl,live.slot 144 (by decide),call⟩
  unfold t
  iterate 4 refine Active.put ?_ _ _ (by decide)
  exact live

theorem PathReadCode.readIndex (code : PathReadCode (loadLinked text 0) start byte source)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+213) w m) (active : Active domain v w pc m)
    (ok : w 10 = 1) (ptr : readLE m 8 (base v+144) = p)
    (size : readLE m 8 (base v+152) = xs.length) (value : SourceOp.Borrow domain m p xs) :
    if xs.length ≤ 8 then
      ∃ n u, Active domain v u pc m ∧ u 19 = VM.unsigned xs ∧
        Link.AtPC text domain s n (start+226) u m
    else PolicyOp.Answer text domain s v pc m false :=
  code.index.run layout image (code.ixCheck.pass image hit ok) active (by decide) ptr size value

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
