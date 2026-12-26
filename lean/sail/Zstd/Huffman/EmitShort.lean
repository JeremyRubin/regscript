import Zstd.Huffman.EmitWide
import Zstd.Sequence.LookMath

/-! A short stream loads only the live bytes. The last byte
    occupies the high end of the window. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem RefillCode.step (code : RefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+295) u m)
    (ptr : u 6 = base) (last : u 7 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 301 else 295))
      (refillByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 6) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : refillByte rv u (m base).toNat 6 = base+1 := by
    change rv.plus (u 6) 1 = _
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

private theorem RefillCode.loop (code : RefillCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 301 else 295)) u m)
    (ptr : u 6 = base) (last : u 7 = base+n) (word : u 28 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 28 = readLE m n base * 256^(8-n) + u 28/256^n ∧ RefillKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+301) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    -- Reuse the single-byte arithmetic at the corresponding registers.
    obtain ⟨inc,val,small,_⟩ :=
      Block.lookByte.values (u := put (put u 5 (u 6)) 16 (u 28)) (base := base)
        ptr (by omega) word (m base).toNat_lt
    let w := refillByte rv u (m base).toNat
    change w 6 = base+1 at inc
    change refillByte rv u (m base).toNat 28 = (m base).toNat * 256^7 + u 28/256 at val
    change w 28 < 2^64 at small
    have finish : w 7 = base+1+n := by
      change u 7 = _
      omega
    obtain ⟨v,output,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,Block.lookByte.prepend m base (u 28) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    refine ⟨v,output,?_,done⟩
    intro i free
    rw [stable i free]
    simp at free
    simp only [refillByte,put,free,↓reduceIte]

theorem RefillCode.shortRun (code : RefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+291) u m)
    (count : u 7 = n) (size : u 6/8 = n) (eight : u 14 = 8)
    (short : n < 8) (fits : base+n < 2^64)
    (safe : u 16+16 < 2^64) (slot : Mapped domain 8 (u 16+16))
    (ptr : readLE m 8 (u 16+16) = base) (bytes : Mapped domain n base) :
    ∃ k v, v 28 = readLE m n base * 256^(8-n) ∧ RefillKept u v ∧
      Link.AtPC text domain s k (start+301) v m := by
  have branch := code.short rv u
  dsimp only at branch
  by_cases empty : n = 0
  · rw [if_pos (by omega)] at branch
    refine ⟨_,_,?_,?_,hit.then_tail image (by decide) branch⟩
    · rw [empty,readLE,Nat.zero_mul]; rfl
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  rw [if_neg (by omega)] at branch
  have load := hit.then_tail image (by decide) branch
  let w := put (put (put u 28 0) 6 base) 7 (base+n)
  have ready : Link.AtPC text domain s (fuel+4) (start+(if n = 0 then 301 else 295)) w m := by
    rw [if_neg empty]
    apply load.then_segment image (k := 2) (by decide)
    rw [code.setup,show rv.plus (put u 28 (rv.plus 0 0) 16) 16 = u 16+16 from
      Nat.mod_eq_of_lt safe]
    refine Link.Reaches.load slot ptr ?_
    rw [show rv.plus base (put u 28 (rv.plus 0 0) 7) = base+n by
      change rv.plus base (u 7) = _; rw [count]; exact Nat.mod_eq_of_lt fits]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨v,value,kept,done⟩ := code.loop image ready rfl rfl
    (by change 0 < 2^64; decide) short fits bytes
  rw [show w 28 = 0 from rfl,Nat.zero_div,Nat.add_zero] at value
  refine ⟨_,v,value,?_,done⟩
  intro i free
  rw [kept i free]
  simp at free
  simp only [w,put,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
