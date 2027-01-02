import ExecHashPathRead

/-! The long PATH form must use at least one selector that the short form
    cannot represent. A short header writes the two selectors in-place. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open Verifier Extensions

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte p len : Nat} {endBytes : Bytes} {f : PathFields}

def PathDecoded (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (f : PathFields) :=
  if f.canonical then
    readLE m 1 (base v+108) = f.index.toNat ∧ readLE m 1 (base v+110) = f.node.toNat ∧
    ∃ n w, Active domain v w pc m ∧ Link.AtPC text domain s n (start+201) w m
  else PolicyOp.Answer text domain s v pc m false

def PathParsed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start p len : Nat) (f : PathFields) (m : RAM) (bs : Bytes) :=
  ∃ a, (∀ i, i ≠ base v+108 → i ≠ base v+110 → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) ∧
    OperandReader (v 11) p len a bs ∧ PathDecoded text domain s v pc start a f

private theorem pathFacts (x : UInt8) :
    (rv.signedKey (rv.signed 8 x.toNat) < rv.signedKey 0 ↔ 128 ≤ x) ∧
    (rv.plus 0 14 < x.toNat ↔ 15 ≤ x) ∧
    (rv.plus x.toNat (2^64-255) < rv.plus 0 (2^64-240) ↔ Packing.regOrWitness x) ∧
    (rv.mask x.toNat 15 ≠ rv.plus 0 15 ↔ x % 16 ≠ 15) ∧
    rv.byte (rv.right x.toNat 4) = (x/16).toNat ∧
    rv.mask x.toNat 15 = (x%16).toNat :=
  (show ∀ i : Fin 256, let a := UInt8.ofFin i
    (rv.signedKey (rv.signed 8 a.toNat) < rv.signedKey 0 ↔ 128 ≤ a) ∧
    (rv.plus 0 14 < a.toNat ↔ 15 ≤ a) ∧
    (rv.plus a.toNat (2^64-255) < rv.plus 0 (2^64-240) ↔ Packing.regOrWitness a) ∧
    (rv.mask a.toNat 15 ≠ rv.plus 0 15 ↔ a % 16 ≠ 15) ∧
    rv.byte (rv.right a.toNat 4) = (a/16).toNat ∧
    rv.mask a.toNat 15 = (a%16).toNat by decide +kernel) x.toFin

private theorem branch {taken fall : Nat} (t : Registers)
    {cond target : Prop} [Decidable cond] [Decidable target] (eq : cond ↔ target) :
    Link.Reaches domain
      (if cond then .tail (address taken) t else .tail (address fall) t) m
      ⟨address (if target then taken else fall), t, m⟩ := by
  by_cases ok : target
  · rw [if_pos (eq.mpr ok), if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (fun h => ok (eq.mp h)), if_neg ok]
  exact Link.Reaches.tail _ _ _ _

private theorem PathTagCode.testNode (code : PathTagCode (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+82) w m) (live : Active domain v w pc m)
    (sel : UInt8) (node : readLE m 1 (base v+110) = sel.toNat) :
    ∃ t, Active domain v t pc m ∧ Link.AtPC text domain s (fuel+4)
      (if Packing.regOrWitness sel then start+400 else start+86) t m := by
  let t := put (put (put w 10 sel.toNat) 10 (rv.plus sel.toNat (2^64-255))) 11
    (rv.plus 0 (2^64-240))
  have frame : Active domain v t pc m := by
    unfold t
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact live
  have step : Link.AtPC text domain s (fuel+4)
      (if Packing.regOrWitness sel then start+400 else start+86) t m := by
    apply hit.then_segment image (by decide)
    rw [code.check,live.slot 110 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) node ?_
    exact branch (taken := start+400) (fall := start+86) t (pathFacts sel).2.2.1
  exact ⟨t,frame,step⟩

private theorem PathTagCode.extended (code : PathTagCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+79) w m) (live : Active domain v w pc m)
    (index : readLE m 1 (base v+108) = f.pair.toNat)
    (node : readLE m 1 (base v+110) = f.last.toNat) (long : ¬128 ≤ f.tag) :
    PathDecoded text domain s v pc start m f := by
  let r := put (put w 10 f.pair.toNat) 11 (rv.plus 0 14)
  have kept : Active domain v r pc m := (live.put _ _ (by decide)).put _ _ (by decide)
  have next : Link.AtPC text domain s (fuel+3)
      (if 15 ≤ f.pair then start+201 else start+82) r m := by
    apply hit.then_segment image (by decide)
    rw [code.index,live.slot 108 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) index ?_
    exact branch (taken := start+201) (fall := start+82) r (pathFacts f.pair).2.1
  unfold PathDecoded
  rw [PathFields.index, if_neg long,PathFields.node,if_neg long]
  by_cases high : 15 ≤ f.pair
  · rw [if_pos high] at next
    rw [if_pos (by simp [PathFields.canonical,high])]
    exact ⟨index,node,_,r,kept,next⟩
  rw [if_neg high] at next
  obtain ⟨t,frame,step⟩ := code.testNode image next kept f.last node
  by_cases fail : Packing.regOrWitness f.last
  · rw [if_pos fail] at step
    rw [if_neg (by simp [PathFields.canonical,long,high,fail])]
    exact frame.toFrame.abort layout image step
  rw [if_neg fail] at step
  rw [if_pos (by simp [PathFields.canonical,fail])]
  exact ⟨index,node,_,t,frame,step.then_tail image (by decide) (code.ok _)⟩

private theorem PathTagCode.unpack (code : PathTagCode (loadLinked text 0) start byte)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+193) w m)
    (live : Active domain v w pc m) (x : UInt8) (pair : readLE m 1 (base v+108) = x.toNat) :
    ∃ n t, Active domain v t pc m ∧ t 10 = x.toNat ∧ t 11 = (Packing.node x).toNat ∧
      Link.AtPC text domain s n (start+198) t m := by
  let r := put (put (put w 10 x.toNat) 11 (rv.mask x.toNat 15)) 12 (rv.plus 0 15)
  have kept : Active domain v r pc m := by
    unfold r
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact live
  obtain ⟨_,_,_,test,_,low⟩ := pathFacts x
  have first : Link.AtPC text domain s (fuel+4)
      (if x % 16 ≠ 15 then start+198 else start+197) r m := by
    apply hit.then_segment image (by decide)
    rw [code.pair,live.slot 108 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) pair ?_
    exact branch (taken := start+198) (fall := start+197) r test
  unfold Packing.node
  by_cases marker : x % 16 = 15
  · rw [if_neg (fun h => h marker)] at first
    rw [if_pos marker]
    exact ⟨_, _,kept.put 11 _ (by decide),rfl,rfl,
      first.then_tail image (by decide) (code.witness rv _)⟩
  rw [if_pos marker] at first
  rw [if_neg marker]
  exact ⟨_,r,kept,rfl,low,first⟩

private theorem PathTagCode.packed (code : PathTagCode (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+193) w m) (live : Active domain v w pc m)
    (short : 128 ≤ f.tag) (pair : readLE m 1 (base v+108) = f.pair.toNat)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m endBytes) :
    PathParsed text domain s v pc start p len f m endBytes := by
  obtain ⟨k,t,held,raw,node,first⟩ := code.unpack image hit live f.pair pair
  let a := storeLE (storeLE m 1 (base v+110) f.node.toNat) 1 (base v+108) f.index.toNat
  have same (i : Nat) (h : i ≠ base v+108) (g : i ≠ base v+110) : a i = m i :=
    (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))
  have := live.stack.top
  refine ⟨a,fun i h g _ => same i h g,input.keep (fun i area => same i (by omega) (by omega)),?_⟩
  rw [PathDecoded,if_pos (by simp [PathFields.canonical,short])]
  have frame : Active domain v t pc a :=
    held.keep (fun _ _ => rfl) (fun i lo hi => same i (by omega) (by omega))
  refine ⟨read_store _ _ _ _ f.index.toNat_lt,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ f.node.toNat_lt),
    k+3,_,frame.put 10 (rv.right (t 10) 4) (by decide),?_⟩
  apply first.then_segment image (by decide)
  rw [code.store,held.slot 110 (by decide),held.slot 108 (by decide)]
  have n : rv.byte (t 11) = f.node.toNat := by
    rw [node,PathFields.node,if_pos short]
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  have ix : rv.byte (rv.right (t 10) 4) = f.index.toNat := by
    rw [raw,PathFields.index,if_pos short]
    exact (pathFacts f.pair).2.2.2.2.1
  exact Link.Reaches.store n (.store ix (.tail _ _ _ _))

theorem PathTagCode.decode (code : PathTagCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+72) w m) (live : Active domain v w pc m)
    (tag : readLE m 1 (base v+109) = f.tag.toNat)
    (pair : readLE m 1 (base v+108) = f.pair.toNat)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m ((if 128 ≤ f.tag then [] else [f.last])++endBytes)) :
    PathParsed text domain s v pc start p len f m endBytes := by
  have image := leaf.toImage
  let t := put w 10 (rv.signed 8 f.tag.toNat)
  have kept : Active domain v t pc m := live.put _ _ (by decide)
  have next : Link.AtPC text domain s (fuel+2)
      (if 128 ≤ f.tag then start+193 else start+74) t m := by
    apply hit.then_segment image (by decide)
    rw [code.tag,live.slot 109 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) tag ?_
    exact branch (taken := start+193) (fall := start+74) t (pathFacts f.tag).1
  by_cases short : 128 ≤ f.tag
  · rw [if_pos short] at next input
    exact code.packed image next kept short pair above separate input
  rw [if_neg short] at next input
  obtain ⟨_,_,ready,link,rd,dst,_,call⟩ := kept.enterByte code.lastCall image next (by decide)
  obtain ⟨_,back,ok,node,rest,_,done⟩ :=
    ready.readByte leaf call link rd dst (by decide) above separate mapped wire
      (b := f.last) (bs := endBytes) input
  have := live.stack.top
  exact ⟨_,fun i _ g away => byteRAM.keep g away,rest,
    code.extended layout image (code.lastCheck.pass image done ok) back
      ((read_same _ _ fun i lo hi => byteRAM.keep (by omega) (by omega)).trans pair) node short⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
