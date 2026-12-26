import Zstd.Sequence.TransitionLookWide
import Zstd.Sequence.LookMath

/-! A short transition read uses the same little-endian recurrence
    as the initial look. The pointer in t3 advances to the end in t2. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem TransitionLookCode.step (code : TransitionLookCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1113) u m)
    (ptr : u 28 = base) (last : u 7 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 1119 else 1113))
      (transitionByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 28) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : transitionByte rv u (m base).toNat 28 = base+1 := by
    change rv.plus (u 28) 1 = _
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

private theorem TransitionLookCode.loop (code : TransitionLookCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 1119 else 1113)) u m)
    (ptr : u 28 = base) (last : u 7 = base+n) (word : u 6 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 6 = readLE m n base * 256^(8-n) + u 6/256^n ∧ TransitionLookKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+1119) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    -- Reuse the single-byte arithmetic at the corresponding registers.
    obtain ⟨inc,val,small,_⟩ :=
      lookByte.values (u := put (put u 5 (u 28)) 16 (u 6)) (base := base)
        ptr (by omega) word (m base).toNat_lt
    let w := transitionByte rv u (m base).toNat
    change w 28 = base+1 at inc
    change transitionByte rv u (m base).toNat 6 = (m base).toNat * 256^7 + u 6/256 at val
    change w 6 < 2^64 at small
    have finish : w 7 = base+1+n := by
      change u 7 = _
      omega
    obtain ⟨v,output,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,lookByte.prepend m base (u 6) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    refine ⟨v,output,?_,done⟩
    intro i free
    rw [stable i free]
    simp at free
    simp only [transitionByte,put,free,↓reduceIte]

theorem TransitionLookCode.shortRun (code : TransitionLookCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+1103) u m)
    (count : u 7 = n) (size : u 6/8 = n) (short : n < 8) (fits : base+n < 2^64)
    (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base) :
    ∃ v, v 6 = readLE m n base * 256^(8-n) ∧ TransitionLookKept u v ∧
      Link.AtPC text domain s (fuel+(if n = 0 then 4 else 8+6*n)) (start+1119) v m := by
  have branch := code.short rv u
  dsimp only at branch
  rw [show put u 28 (rv.plus 0 8) 28 = 8 from rfl] at branch
  by_cases empty : n = 0
  · rw [if_neg (by omega)] at branch
    have zero := hit.then_tail image (by decide) branch
    rw [if_pos empty]
    refine ⟨_,?_,?_,zero.then_tail image (by decide) (code.zero rv _)⟩
    · rw [empty,readLE,Nat.zero_mul]; rfl
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  rw [if_pos (by omega)] at branch
  have load := hit.then_tail image (by decide) branch
  let w := transitionSetup rv (put u 28 8) base
  have ready : Link.AtPC text domain s (fuel+2+6) (start+1113) w m := by
    apply load.then_segment image (by decide)
    rw [code.setup,show rv.plus (put u 28 (rv.plus 0 8) 2) 88 = u 2+88 from
      Nat.mod_eq_of_lt stack]
    exact Link.Reaches.load slot ptr (Link.Reaches.tail _ _ _ _)
  obtain ⟨first,zero,last,_⟩ := lookSetup.values
    (u := put u 17 (u 7)) (n := n) count (by omega) fits
  have stop : (if n = 0 then 1119 else 1113) = (1113 : Nat) := if_neg empty
  obtain ⟨v,value,kept,done⟩ := code.loop image (u := w) (fuel := fuel+2+6)
    (by rw [stop]; exact ready) first last (by change 0 < 2^64; decide) short fits bytes
  change w 6 = 0 at zero
  rw [zero,Nat.zero_div,Nat.add_zero] at value
  rw [if_neg empty,← Nat.add_assoc]
  refine ⟨v,value,?_,done⟩
  intro i free
  rw [kept i free]
  simp at free
  simp only [w,transitionSetup,put,free,↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
