import Zstd.Sequence.LookMath
import Link.Effects

/-! At +907 t0 is the next byte and a7 is the exclusive end.
    The loop terminates after precisely their distance in bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {u : Registers}
  {m : RAM} {start fuel n base : Nat}

private theorem LookCode.step (code : LookCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+907) u m)
    (ptr : u 5 = base) (last : u 17 = base+(n+1)) (room : base+(n+1) < 2^64)
    (mapped : Mapped domain (n+1) base) :
    Link.AtPC text domain s (fuel+6) (start+(if n = 0 then 913 else 907))
      (lookByte rv u (m base).toNat) m := by
  have read : Mapped domain 1 base := fun i lo hi => mapped i lo (by omega)
  have addr : rv.plus (u 5) 0 = base := by rw [ptr]; exact Nat.mod_eq_of_lt (by omega)
  have value : readLE m 1 base = (m base).toNat := by simp [readLE]
  have inc : lookByte rv u (m base).toNat 5 = base+1 := by
    change rv.plus (u 5) 1 = _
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

private theorem LookCode.loop (code : LookCode (loadLinked text 0) start)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+(if n = 0 then 913 else 907)) u m)
    (ptr : u 5 = base) (last : u 17 = base+n) (word : u 16 < 2^64)
    (short : n < 8) (room : base+n < 2^64) (mapped : Mapped domain n base) :
    ∃ v, v 16 = readLE m n base * 256^(8-n) + u 16/256^n ∧ LookKept u v ∧
      Link.AtPC text domain s (fuel+6*n) (start+913) v m := by
  induction n generalizing fuel u base with
  | zero => exact ⟨u,by simp [readLE],fun _ _ => rfl,hit⟩
  | succ n ih =>
    rw [if_neg (by omega)] at hit
    have step := code.step image hit ptr last room mapped
    obtain ⟨inc,val,small,keep⟩ :=
      lookByte.values ptr (by omega) word (m base).toNat_lt
    have finish : lookByte rv u (m base).toNat 17 = base+1+n := by
      change u 17 = _
      omega
    obtain ⟨v,output,stable,done⟩ := ih step inc finish small (by omega) (by omega)
      (fun i lo hi => mapped i (by omega) (by omega))
    rw [val,lookByte.prepend m base (u 16) (by omega)] at output
    rw [show fuel+6+6*n = fuel+6*(n+1) by omega] at done
    exact ⟨v,output,keep.trans stable,done⟩

theorem LookCode.shortRun (code : LookCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+854) u m)
    (count : u 17 = n) (size : u 16/8 = n) (short : n < 8) (fits : base+n < 2^64)
    (stack : u 2+88 < 2^64) (slot : Mapped domain 8 (u 2+88))
    (ptr : readLE m 8 (u 2+88) = base) (bytes : Mapped domain n base) :
    ∃ k v, v 16 = readLE m n base * 256^(8-n) ∧ LookKept u v ∧
      Link.AtPC text domain s (fuel+k) (start+913) v m := by
  have branch := code.short rv u
  dsimp only at branch
  rw [show put u 5 (rv.plus 0 8) 5 = 8 from rfl] at branch
  have preserve : LookKept u (put u 5 8) := by
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  by_cases empty : n = 0
  · rw [if_neg (by omega)] at branch
    have zero := hit.then_tail image (by decide) branch
    refine ⟨4,_,?_,preserve.trans ?_,zero.then_tail image (by decide) (code.zero rv _)⟩
    · rw [empty,readLE,Nat.zero_mul]; rfl
    intro i free
    simp at free
    simp only [put,free,↓reduceIte]
  rw [if_pos (by omega)] at branch
  have load := hit.then_tail image (by decide) branch
  have ready : Link.AtPC text domain s (fuel+2+6) (start+907)
      (lookSetup rv (put u 5 8) base) m := by
    apply load.then_segment image (by decide)
    rw [code.setup,show rv.plus (put u 5 (rv.plus 0 8) 2) 88 = u 2+88 from
      Nat.mod_eq_of_lt stack]
    exact Link.Reaches.load slot ptr (Link.Reaches.tail _ _ _ _)
  obtain ⟨first,zero,last,setup⟩ := lookSetup.values
    (u := put u 5 8) count (by omega) fits
  have stop : (if n = 0 then 913 else 907) = (907 : Nat) := if_neg empty
  obtain ⟨v,value,kept,done⟩ := code.loop image
    (by rw [stop]; exact ready) first last (by rw [zero]; decide) short fits bytes
  rw [zero,Nat.zero_div,Nat.add_zero] at value
  exact ⟨8+6*n,v,value,preserve.trans (setup.trans kept),by rw [← Nat.add_assoc]; exact done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
