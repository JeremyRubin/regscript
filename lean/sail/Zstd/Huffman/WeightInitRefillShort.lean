import Zstd.Huffman.WeightInitRefillWide
import Zstd.Sequence.LookMath

/-! A short weight stream uses a reverse byte loop. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem WeightRefillCode.step (code : WeightRefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+722) u m)
    (ptr : u 30 = base) (last : u 29 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 728 else 722))
      (weightRefillByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 30) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : weightRefillByte rv u (m base).toNat 30 = base+1 := by
    change rv.plus (u 30) 1 = _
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

private theorem WeightRefillCode.loop (code : WeightRefillCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 728 else 722)) u m)
    (ptr : u 30 = base) (last : u 29 = base+n) (word : u 28 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 28 = readLE m n base * 256^(8-n) + u 28/256^n ∧ WeightRefillKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+728) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    -- Reuse the single-byte arithmetic at the corresponding registers.
    obtain ⟨inc,val,small,_⟩ :=
      lookByte.values (u := put (put u 5 (u 30)) 16 (u 28)) (base := base)
        ptr (by omega) word (m base).toNat_lt
    let w := weightRefillByte rv u (m base).toNat
    change w 30 = base+1 at inc
    change weightRefillByte rv u (m base).toNat 28 = (m base).toNat * 256^7 + u 28/256 at val
    change w 28 < 2^64 at small
    have finish : w 29 = base+1+n := by
      change u 29 = _
      omega
    obtain ⟨v,output,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,lookByte.prepend m base (u 28) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    refine ⟨v,output,?_,done⟩
    intro i free
    rw [stable i free]
    simp at free
    simp only [weightRefillByte,put,free,↓reduceIte]

theorem WeightRefillCode.shortRun (code : WeightRefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+716) u m)
    (data : u 10 = base) (count : u 29 = n) (size : u 28/8 = n) (eight : u 17 = 8)
    (short : n < 8) (fits : base+n < 2^64) (bytes : Mapped domain n base) :
    ∃ k v, v 28 = readLE m n base * 256^(8-n) ∧ WeightRefillKept u v ∧
      Link.AtPC text domain s k (start+692) v m := by
  have branch := code.short rv u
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
  let w := weightRefillShort rv u
  have ready := load.then_tail image (by decide) (code.setup rv _)
  have ptr : w 30 = base := by
    change rv.plus (u 10) 0 = _
    rw [data]
    exact Nat.mod_eq_of_lt (by omega)
  have last : w 29 = base+n := by
    change rv.plus (u 10) (u 29) = _
    rw [data,count]
    exact Nat.mod_eq_of_lt fits
  have stop : (if n = 0 then 728 else 722) = (722 : Nat) := if_neg empty
  obtain ⟨v,value,kept,done⟩ := code.loop image (u := w) (fuel := fuel+1+3)
    (by rw [stop]; exact ready) ptr last (by change 0 < 2^64; decide) short fits bytes
  rw [show w 28 = 0 from rfl,Nat.zero_div,Nat.add_zero] at value
  refine ⟨_,v,value,?_,done.then_tail image (by decide) (code.done rv _)⟩
  intro i free
  rw [kept i free]
  simp at free
  simp only [w,weightRefillShort,put,free,↓reduceIte]


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
