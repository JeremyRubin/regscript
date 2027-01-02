import ExecHashChainHeader

/-! CHAIN routes a packed seed directly to rs_source or the witness reader.
    Only a long header needs a fifth byte and a minimality check. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Verifier Extensions

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc start fuel byte p len : Nat} {endBytes : Bytes} {f : ChainFields}

def SeedReady (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers) (pc start : Nat)
    (m : RAM) (seed : UInt8) :=
  ∃ n w, Active domain v w pc m ∧ rv.mask (w 10) 255 = seed.toNat ∧
    Link.AtPC text domain s n (if seed = 255 then start+245 else start+122) w m

private theorem tagFacts (x : UInt8) :
    (rv.signedKey (rv.plus 0 (2^64-17)) < rv.signedKey (rv.signed 8 x.toNat)
      ↔ ¬shortChain x) ∧
    rv.byte (rv.right (rv.left (rv.signed 8 x.toNat) 57) 61) = (x / 16 % 8).toNat ∧
    rv.mask (rv.join (chainMask rv (rv.signed 8 x.toNat))
      (rv.mask (rv.signed 8 x.toNat) 15)) 255 = (Packing.node x).toNat :=
  (show ∀ i : Fin 256, let a := UInt8.ofFin i
    let y := rv.signed 8 a.toNat
    (rv.signedKey (rv.plus 0 (2^64-17)) < rv.signedKey y ↔ ¬shortChain a) ∧
    rv.byte (rv.right (rv.left y 57) 61) = (a / 16 % 8).toNat ∧
    rv.mask (rv.join (chainMask rv y) (rv.mask y 15)) 255 = (Packing.node a).toNat
    by decide +kernel) x.toFin

private theorem uncompressed (x : UInt8) :
    rv.mask x.toNat 255 = x.toNat ∧
    (rv.mask (rv.plus x.toNat 1) 255 ≥ rv.plus 0 16 ↔ !Packing.regOrWitness x) ∧
    (!Packing.regOrWitness x → x ≠ 255) :=
  (show ∀ i : Fin 256, let a := UInt8.ofFin i
    rv.mask a.toNat 255 = a.toNat ∧
    (rv.mask (rv.plus a.toNat 1) 255 ≥ rv.plus 0 16 ↔ !Packing.regOrWitness a) ∧
    (!Packing.regOrWitness a → a ≠ 255) by decide +kernel) x.toFin

private theorem ChainTagCode.extended (code : ChainTagCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+184) w m) (live : Active domain v w pc m)
    (seed : readLE m 1 (base v+96) = f.tag.toNat)
    (count : readLE m 1 (base v+167) = f.last.toNat) (long : ¬ shortChain f.tag) :
    if f.canonical then SeedReady text domain s v pc start m f.seed
    else PolicyOp.Answer text domain s v pc m false := by
  let r := put (put (put w 11 f.last.toNat) 10 f.tag.toNat) 12 (rv.plus 0 6)
  have kept : Active domain v r pc m := by
    unfold r
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact live
  have next : Link.AtPC text domain s (fuel+4)
      (if 7 ≤ f.last then start+119 else start+188) r m := by
    apply hit.then_segment image (by decide)
    rw [code.long, live.slot 167 (by decide), live.slot 96 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) count ?_
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) seed ?_
    change Link.Reaches _ (if 6 < f.last.toNat then _ else _) _ _
    have eq : 6 < f.last.toNat ↔ 7 ≤ f.last :=
      (show ∀ i : Fin 256, (6 < i.val) ↔ 7 ≤ UInt8.ofFin i by decide) f.last.toFin
    by_cases ok : 7 ≤ f.last
    · rw [if_pos (eq.mpr ok), if_pos ok]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg (fun h => ok (eq.mp h)), if_neg ok]
    exact Link.Reaches.tail _ _ _ _
  rw [ChainFields.seed, if_neg long]
  obtain ⟨raw,valid,other⟩ := uncompressed f.tag
  by_cases big : 7 ≤ f.last
  · rw [if_pos big] at next
    rw [if_pos (by simp [ChainFields.canonical,big])]
    have step := code.wide rv r
    dsimp only at step
    rw [show rv.mask (r 10) 255 = f.tag.toNat from raw,
      show rv.plus 0 255 = 255 from rfl] at step
    let t := put (put r 11 f.tag.toNat) 12 255
    have held : Active domain v t pc m := (kept.put _ _ (by decide)).put _ _ (by decide)
    refine ⟨fuel+4+3, t, held, raw, ?_⟩
    by_cases eq : f.tag = 255
    · rw [if_pos eq]
      rw [if_pos (show t 11 = t 12 from congrArg UInt8.toNat eq)] at step
      exact next.then_tail image (by decide) step
    rw [if_neg eq]
    rw [if_neg (show t 11 ≠ t 12 from fun h => eq (UInt8.toNat_inj.mp h))] at step
    exact next.then_tail image (by decide) step
  rw [if_neg big] at next
  have step := code.rare rv r
  dsimp only at step
  let t := put (put (put r 11 (rv.plus f.tag.toNat 1)) 11
    (rv.mask (rv.plus f.tag.toNat 1) 255)) 12 (rv.plus 0 16)
  have held : Active domain v t pc m := by
    unfold t
    iterate 3 refine Active.put ?_ _ _ (by decide)
    exact kept
  change runSegment _ _ _ _ _ = if t 11 ≥ t 12 then _ else _ at step
  have canon : f.canonical ↔ !Packing.regOrWitness f.tag := by simp [ChainFields.canonical,big,long]
  by_cases ok : !Packing.regOrWitness f.tag
  · rw [if_pos (canon.mpr ok)]
    rw [if_pos (show t 11 ≥ t 12 from valid.mpr ok)] at step
    refine ⟨fuel+4+4,t,held,raw,?_⟩
    rw [if_neg (other ok)]
    exact next.then_tail image (by decide) step
  rw [if_neg (fun h => ok (canon.mp h))]
  rw [if_neg (show ¬t 11 ≥ t 12 from fun h => ok (valid.mp h))] at step
  exact held.toFrame.abort layout image
    ((next.then_tail image (by decide) step).then_tail image (by decide) (code.denied _))

private theorem shortRegs (op : Alu) (active : Active domain v w pc m) :
    let t := chainShort op w
    Active domain v t pc m ∧ t 11 = op.mask (t 10) 255 ∧ t 12 = op.plus 0 255 ∧
      t 10 = op.join (chainMask op (w 10)) (op.mask (w 10) 15) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  unfold chainShort
  iterate 9 refine Active.put ?_ _ _ (by decide)
  exact active

def TagResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start p len : Nat) (f : ChainFields) (m : RAM) (bs : Bytes) :=
  ∃ a, (∀ i, i ≠ base v+96 → i ≠ base v+167 → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i) ∧
    OperandReader (v 11) p len a bs ∧ readLE a 1 (base v+167) = f.count.toNat ∧
    (if f.canonical then SeedReady text domain s v pc start a f.seed
      else PolicyOp.Answer text domain s v pc a false)

private theorem ChainTagCode.packed (code : ChainTagCode (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+110) w m) (live : Active domain v w pc m)
    (short : shortChain f.tag) (tag : w 10 = rv.signed 8 f.tag.toNat)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p len m endBytes) :
    TagResult text domain s v pc start p len f m endBytes := by
  let t := chainShort rv w
  obtain ⟨kept, masked, limit, sel⟩ := shortRegs rv live
  have facts := tagFacts f.tag
  have count : rv.byte (rv.right (rv.left (w 10) 57) 61) = f.count.toNat := by
    rw [tag,ChainFields.count,if_pos short]; exact facts.2.1
  have value : rv.mask (t 10) 255 = f.seed.toNat := by
    unfold t
    rw [sel,tag,ChainFields.seed,if_pos short]; exact facts.2.2
  let a := storeLE (storeLE m 1 (base v+167) f.count.toNat) 1 (base v+96) (rv.byte (t 10))
  have same (i : Nat) (h : i ≠ base v+96) (g : i ≠ base v+167) : a i = m i :=
    (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))
  have := live.stack.top
  refine ⟨a, fun i h g _ => same i h g, input.keep (fun i area => same i (by omega) (by omega)),
    (read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ f.count.toNat_lt), ?_⟩
  rw [if_pos (by simp [ChainFields.canonical,short])]
  refine ⟨fuel+12,t,kept.keep (fun _ _ => rfl) (fun i lo hi => same i (by omega) (by omega)),value,?_⟩
  have witness : t 11 = t 12 ↔ f.seed = 255 := by
    rw [show t 11 = f.seed.toNat from masked.trans value, show t 12 = (255:UInt8).toNat from limit]
    exact UInt8.toNat_inj
  apply hit.then_segment image (by decide)
  rw [code.short, live.slot 167 (by decide), live.slot 96 (by decide),count]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  change Link.Reaches _ (if t 11 = t 12 then _ else _) _ _
  by_cases yes : f.seed = 255
  · rw [if_pos (witness.mpr yes), if_pos yes]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (fun h => yes (witness.mp h)),if_neg yes]
  exact Link.Reaches.tail _ _ _ _

theorem ChainTagCode.decode (code : ChainTagCode (loadLinked text 0) start byte)
    (layout : Layout (loadLinked text 0) start) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+107) w m) (live : Active domain v w pc m)
    (tag : readLE m 1 (base v+96) = f.tag.toNat)
    (above : v 2 ≤ v 11) (separate : p+len ≤ base v ∨ v 2 ≤ p)
    (mapped : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m ((if shortChain f.tag then [] else [f.last])++endBytes)) :
    TagResult text domain s v pc start p len f m endBytes := by
  have image := leaf.toImage
  let t := put (put w 10 (rv.signed 8 f.tag.toNat)) 11 (rv.plus 0 (2^64-17))
  have kept : Active domain v t pc m := (live.put _ _ (by decide)).put _ _ (by decide)
  have next : Link.AtPC text domain s (fuel+3)
      (if shortChain f.tag then start+110 else start+179) t m := by
    apply hit.then_segment image (by decide)
    rw [code.tag, live.slot 96 (by decide)]
    have := live.stack.top
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) tag ?_
    have test : rv.signedKey (t 11) < rv.signedKey (t 10) ↔ ¬shortChain f.tag := (tagFacts _).1
    change Link.Reaches _ (if rv.signedKey (t 11) < rv.signedKey (t 10) then _ else _) _ _
    by_cases short : shortChain f.tag
    · rw [if_neg (fun h => test.mp h short), if_pos short]
      exact Link.Reaches.tail _ _ _ _
    rw [if_pos (test.mpr short), if_neg short]
    exact Link.Reaches.tail _ _ _ _
  by_cases short : shortChain f.tag
  · rw [if_pos short] at next input
    exact code.packed image next kept short rfl above separate input
  rw [if_neg short] at next input
  obtain ⟨_,_,ready,link,rd,dst,_,call⟩ := kept.enterByte code.countCall image next (by decide)
  obtain ⟨_,back,ok,count,rest,_,done⟩ :=
    ready.readByte leaf call link rd dst (by decide) above separate mapped wire
      (b := f.last) (bs := endBytes) input
  have := live.stack.top
  refine ⟨_,fun i _ g away => byteRAM.keep g away,rest,?_,?_⟩
  · rw [ChainFields.count,if_neg short]; exact count
  exact code.extended layout image (code.countCheck.pass image done ok) back
    ((read_same _ _ fun i lo hi => byteRAM.keep (by omega) (by omega)).trans tag) count short

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
