import Zstd.Sequence.RefillWide
import Zstd.Sequence.LookMath

/-! A short refill folds bytes into a left-aligned word exactly as in
    the initial look. The loop leaves the match table pointer intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem RefillCode.step (code : RefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1005) u m)
    (ptr : u 14 = base) (last : u 13 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 1011 else 1005))
      (refillByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 14) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : refillByte rv u (m base).toNat 14 = base+1 := by
    change rv.plus (u 14) 1 = _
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
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 1011 else 1005)) u m)
    (ptr : u 14 = base) (last : u 13 = base+n) (word : u 11 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 11 = readLE m n base * 256^(8-n) + u 11/256^n ∧ v 16 = u 16 ∧ RefillKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+1011) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],rfl,fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    -- Reuse the single-byte arithmetic at the corresponding registers.
    obtain ⟨inc,val,small,_⟩ :=
      lookByte.values (u := put (put u 5 (u 14)) 16 (u 11)) (base := base)
        ptr (by omega) word (m base).toNat_lt
    let w := refillByte rv u (m base).toNat
    change w 14 = base+1 at inc
    change refillByte rv u (m base).toNat 11 = (m base).toNat * 256^7 + u 11/256 at val
    change w 11 < 2^64 at small
    have finish : w 13 = base+1+n := by
      change u 13 = _
      omega
    obtain ⟨v,output,ml,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,lookByte.prepend m base (u 11) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    refine ⟨v,output,ml,?_,done⟩
    intro i free
    rw [stable i free]
    simp at free
    simp only [refillByte,put,free,↓reduceIte]

theorem RefillCode.shortRun (code : RefillCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+996) u m)
    (count : u 13 = n) (size : u 11/8 = n) (short : n < 8) (fits : base+n < 2^64)
    (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base)
    (ml : Mapped domain 8 (u 2+48)) :
    ∃ v, v 11 = readLE m n base * 256^(8-n) ∧ v 16 = readLE m 8 (u 2+48) ∧
      RefillKept u v ∧
      Link.AtPC text domain s (fuel+(if n = 0 then 5 else 6+6*n)) (start+1011) v m := by
  have branch := code.short rv u
  dsimp only at branch
  rw [show put u 14 (rv.plus 0 8) 14 = 8 from rfl] at branch
  have addr : rv.plus (put u 14 (rv.plus 0 8) 2) 48 = u 2+48 :=
    Nat.mod_eq_of_lt (by omega : u 2+48 < 2^64)
  by_cases empty : n = 0
  · rw [if_neg (by omega)] at branch
    have zero := hit.then_tail image (by decide) branch
    rw [if_pos empty]
    refine ⟨put (put (put u 14 8) 11 0) 16 (readLE m 8 (u 2+48)),?_,rfl,?_,?_⟩
    · rw [empty,readLE,Nat.zero_mul]; rfl
    · intro i free
      simp at free
      simp only [put,free,↓reduceIte]
    change Link.AtPC _ _ _ (fuel+2+3) _ _ _
    apply zero.then_segment image (by decide)
    rw [code.zero,addr]
    exact Link.Reaches.load ml rfl (Link.Reaches.tail _ _ _ _)
  rw [if_pos (by omega)] at branch
  have load := hit.then_tail image (by decide) branch
  let w := refillSetup rv (put u 14 8) base (readLE m 8 (u 2+48))
  have ready : Link.AtPC text domain s (fuel+2+4) (start+1005) w m := by
    apply load.then_segment image (by decide)
    rw [code.setup,addr,show rv.plus (put u 14 (rv.plus 0 8) 2) 88 = u 2+88 from
      Nat.mod_eq_of_lt stack]
    exact Link.Reaches.load slot ptr (Link.Reaches.load ml rfl (Link.Reaches.tail _ _ _ _))
  have last : w 13 = base+n := by
    change rv.plus base (u 13) = _
    rw [count]
    exact Nat.mod_eq_of_lt fits
  have stop : (if n = 0 then 1011 else 1005) = (1005 : Nat) := if_neg empty
  obtain ⟨v,value,table,kept,done⟩ := code.loop image (u := w) (fuel := fuel+2+4)
    (by rw [stop]; exact ready) rfl last (by change 0 < 2^64; decide) short fits bytes
  rw [show w 11 = 0 from rfl,Nat.zero_div,Nat.add_zero] at value
  rw [if_neg empty,← Nat.add_assoc]
  refine ⟨v,value,table,?_,done⟩
  intro i free
  rw [kept i free]
  simp at free
  simp only [w,refillSetup,put,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
