import Zstd.Huffman.WeightInitWide
import Zstd.Sequence.LookMath

/-! A short weight stream uses a reverse byte loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem WeightInitCode.step (code : WeightInitCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+646) u m)
    (ptr : u 15 = base) (last : u 11 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 652 else 646))
      (weightLookByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 15) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : weightLookByte rv u (m base).toNat 15 = base+1 := by
    change rv.plus (u 15) 1 = _
    rw [ptr]
    exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.next,addr]
  refine Link.Reaches.load read value ?_
  dsimp only
  rw [inc,last]
  by_cases done : n = 0
  · rw [if_pos done,if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg done,if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

private theorem WeightInitCode.loop (code : WeightInitCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 652 else 646)) u m)
    (ptr : u 15 = base) (last : u 11 = base+n) (word : u 17 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 17 = readLE m n base * 256^(8-n) + u 17/256^n ∧ WeightLookKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+652) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    -- Reuse the single-byte arithmetic at the corresponding registers.
    obtain ⟨inc,val,small,_⟩ :=
      lookByte.values (u := put (put u 5 (u 15)) 16 (u 17)) (base := base)
        ptr (by omega) word (m base).toNat_lt
    let w := weightLookByte rv u (m base).toNat
    change w 15 = base+1 at inc
    change weightLookByte rv u (m base).toNat 17 = (m base).toNat * 256^7 + u 17/256 at val
    change w 17 < 2^64 at small
    have finish : w 11 = base+1+n := by
      change u 11 = _
      omega
    obtain ⟨v,output,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,lookByte.prepend m base (u 17) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    refine ⟨v,output,?_,done⟩
    intro i free
    rw [stable i free]
    simp at free
    simp only [weightLookByte,put,free,↓reduceIte]

theorem WeightInitCode.shortRun (code : WeightInitCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+547) u m)
    (data : u 10 = base) (count : u 11 = n) (size : u 15/8 = n)
    (short : n < 8) (fits : base+n < 2^64) (bytes : Mapped domain n base) :
    ∃ k v, v 17 = readLE m n base * 256^(8-n) ∧ WeightLookKept u v ∧
      Link.AtPC text domain s k (start+652) v m := by
  have branch := code.short rv u
  dsimp only at branch
  rw [show put u 17 (rv.plus 0 8) 17 = 8 from rfl] at branch
  by_cases empty : n = 0
  · rw [if_neg (by omega)] at branch
    have zero := hit.then_tail image (by decide) branch
    refine ⟨_,_,?_,?_,zero.then_tail image (by decide) (code.zero rv _)⟩
    · rw [empty,readLE,Nat.zero_mul]; rfl
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  rw [if_pos (by omega)] at branch
  have load := hit.then_tail image (by decide) branch
  let w := weightShort rv (put u 17 8)
  have ready := load.then_tail image (by decide) (code.setup rv _)
  have ptr : w 15 = base := by
    change rv.plus (u 10) 0 = _
    rw [data]
    exact Nat.mod_eq_of_lt (by omega)
  have last : w 11 = base+n := by
    change rv.plus (rv.plus (u 10) (u 11)) (rv.ltU (u 11) 1) = _
    rw [data,count,show rv.ltU n 1 = 0 by change sltu _ _ = _; rw [sltu,if_neg (by omega)],
      show rv.plus base n = base+n from Nat.mod_eq_of_lt fits]
    exact Nat.mod_eq_of_lt fits
  have stop : (if n = 0 then 652 else 646) = (646 : Nat) := if_neg empty
  obtain ⟨v,value,kept,done⟩ := code.loop image (u := w) (fuel := fuel+2+5)
    (by rw [stop]; exact ready) ptr last (by change 0 < 2^64; decide) short fits bytes
  rw [show w 17 = 0 from rfl,Nat.zero_div,Nat.add_zero] at value
  refine ⟨_,v,value,?_,done⟩
  intro i free
  rw [kept i free]
  simp at free
  simp only [w,weightShort,put,free,↓reduceIte]


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
