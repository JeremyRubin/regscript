import RegScript.Nano.Walk.Batch

namespace RegScript.NanoBase.WalkBatch
open ControlBranch CandidateProbe OperandFrame

private theorem digit (wire : List UInt8) (j : Nat) :
    (UlebWidth.number wire).testBit j =
      (wire[j/7]?).any (fun b => b.toNat.testBit (j%7)) := by
  induction wire generalizing j with
  | nil => simp [UlebWidth.number]
  | cons b tail ih =>
    change (b.toNat%128+2^7*UlebWidth.number tail).testBit j=_
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide : 0<128))]
    by_cases first : j<7
    · simp only [first,if_true,Nat.div_eq_of_lt first,List.getElem?_cons_zero,Option.any_some,Nat.mod_eq_of_lt first]
      rw [Nat.testBit_mod_two_pow];simp [first]
    · rw [if_neg first,ih,show j/7=(j-7)/7+1 by omega,List.getElem?_cons_succ,show (j-7)%7=j%7 by omega]

private def fieldPins (p : Ports n m bs cs) (off w : Nat) (i : Fin 32) : Source n :=
  if i.val/7<w then .pin (p.bytes (off+i.val/7) ⟨i.val%7,by omega⟩) else .literal false

/-- The arithmetic right operand is assembled from the actual seven
payload bits of each consumed byte. -/
theorem deltaBits (p : Ports n m bs cs) (f : Frame m) (off : Nat) (wire suffix : List UInt8) (value : Nat)
    (read : ReleaseBatch.u32 wire=some (value,suffix))
    (encoded : ∀ j (ok : j<wire.length-suffix.length),octet f (getByte p (off+j))=wire[j]'(by omega)) :
    (fun i => (fieldPins p off (wire.length-suffix.length) i).read (p.source.get f)) =
      (fun i => value.testBit i.val) := by
  have val := (UlebWidth.width_eq read).1
  funext i
  rw [←val,digit]
  by_cases present : i.val/7<wire.length-suffix.length
  · have at_ : i.val/7<(wire.take (wire.length-suffix.length)).length := by simp;omega
    simp only [fieldPins,present,if_true,Source.read,List.getElem?_eq_getElem at_,Option.any_some,List.getElem_take]
    have bit := congrArg (fun b : UInt8 => b.toBitVec.getLsbD (i.val%7)) (encoded (i.val/7) present)
    rw [octet_at _ _ ⟨i.val%7,by omega⟩] at bit
    exact bit
  · simp [fieldPins,present,Source.read]

private theorem seen (r : Layout a m) (slot : Layout b m) (away : before r slot) (f : Frame m) (bits : Frame b) :
    r.get (slot.put f bits)=r.get f := by funext i;simp [Layout.get,Layout.put,away i]

private theorem pair (input : Layout 64 m) (f : Frame m) (old value : BitVec 32) :
    let lo := input.inside (Product.left 32 32)
    let hi := input.inside (Product.right 32 32)
    let mid := lo.put f (fun i => old.getLsbD i.val)
    let g := hi.put mid (fun i => value.getLsbD i.val)
    bits (input.get g)=value++old := by
  dsimp only
  simp only [Layout.inside_put,Layout.get_put,Layout.put_put]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bits_at _ ⟨j,hj⟩,BitVec.getLsbD_append]
  by_cases low : j<32
  · simp [Product.left,Product.right,Layout.slice,Layout.put,low,Nat.not_le.mpr low]
  · simp [Product.right,Layout.slice,Layout.put,low,Nat.le_of_not_gt low,show j-32<32 by omega]

/-- Partial writes to the age calculator stay within its input, work and
result regions. Negative ages and uint32 overflows fail the bound. -/
theorem ageAddress (p : Ports n m bs cs) (f : Frame m) (slot : Fin 255) (off cap old value : Nat)
    (wire suffix : List UInt8) (read : ReleaseBatch.u32 wire=some (value,suffix)) (bound : cap<2^32)
    (oldBound : old<2^32) (valueBound : value<2^32)
    (stored : (cursorAge p.scratch slot).get f=fun i => old.testBit i.val)
    (data : ∀ j (ok : j<wire.length-suffix.length),octet f (getByte p (off+j))=wire[j]'(by omega))
    (ageInput : before (cursorAge p.scratch slot) ((deltaInput p.scratch).inside (Product.left 32 32)))
    (srcLow : before p.source ((deltaInput p.scratch).inside (Product.left 32 32)))
    (srcHigh : before p.source ((deltaInput p.scratch).inside (Product.right 32 32)))
    (inputWork : before (deltaInput p.scratch) (ageWork p.scratch)) (workResult : before (ageWork p.scratch) (ageResult p.scratch)) :
    ∃ g,run (applyDelta p slot off (wire.length-suffix.length)) f=some g ∧
      let addr := (bits ((ageResult p.scratch).get g)).toNat
      let age := ReleaseBatch.nextAge old value
      (addr≤cap ↔ 0≤age ∧ age≤(cap : Int)) ∧ (addr≤cap → (addr : Int)=age) ∧
      ∀ j, ((deltaInput p.scratch).inside (Product.left 32 32)).localPin j=none →
        ((deltaInput p.scratch).inside (Product.right 32 32)).localPin j=none →
        (ageWork p.scratch).localPin j=none → (ageResult p.scratch).localPin j=none → g j=f j := by
  let input := deltaInput p.scratch
  let lo := input.inside (Product.left 32 32)
  let hi := input.inside (Product.right 32 32)
  let oldBits := fun i : Fin 32 => old.testBit i.val
  let newBits := fun i : Fin 32 => value.testBit i.val
  let mid := lo.put f oldBits
  let start := hi.put mid newBits
  let w := wire.length-suffix.length
  have first := Layout.load_all (cursorAge p.scratch slot) lo ageInput (fun i => .pin i) f
  change run _ f=some (lo.put f ((cursorAge p.scratch slot).get f)) at first
  rw [stored] at first
  have keep := seen p.source lo srcLow f oldBits
  have second := Layout.load_all p.source hi srcHigh (fieldPins p off w) mid
  rw [keep,deltaBits p f off wire suffix value read data] at second
  have base : (fun i : Fin 32 => (BitVec.ofNat 32 old).getLsbD i.val)=oldBits := by
    funext i;rw [BitVec.getLsbD_ofNat];simp [oldBits,i.isLt]
  have num : (fun i : Fin 32 => (BitVec.ofNat 32 value).getLsbD i.val)=newBits := by
    funext i;rw [BitVec.getLsbD_ofNat];simp [newBits,i.isLt]
  have lanes := pair input f (BitVec.ofNat 32 old) (BitVec.ofNat 32 value)
  rw [base,num] at lanes
  obtain ⟨g,ran,result,unchanged⟩ := BatchAge.body_eq input (ageWork p.scratch) (ageResult p.scratch) start inputWork workResult
  have tested := BatchAge.address (BitVec.ofNat 32 old) (BitVec.ofNat 32 value) cap bound
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt oldBound,Nat.mod_eq_of_lt valueBound] at tested
  change bits (input.get start)=_ at lanes
  rw [lanes] at result
  refine ⟨g,?_,?_,?_,?_⟩
  · change (run ((cursorAge p.scratch slot).load lo (fun i => .pin i) (List.finRange _)) f).bind (fun t =>
      (run (p.source.load hi (fieldPins p off w) (List.finRange _)) t).bind (fun u => run (BatchAge.body input (ageWork p.scratch) (ageResult p.scratch)) u))=some g
    rw [first,Option.bind_some,second,Option.bind_some];exact ran
  · rw [result];exact tested.1
  · rw [result];exact tested.2
  · intro j l h work out
    rw [unchanged j out work]
    change hi.put (lo.put f oldBits) newBits j=f j
    change lo.localPin j=none at l
    change hi.localPin j=none at h
    simp only [Layout.put,h,l]

end RegScript.NanoBase.WalkBatch
