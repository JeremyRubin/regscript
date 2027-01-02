import ExecJoinEnter

/-! Only a literal count of one triggers the peek. The reader's cursor
still points at the selector when either consumer takes over. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Join

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start writer byte segments fuel p len : Nat}
  {tag sel : UInt8} {bs : Bytes}

private theorem sign (sel : UInt8) :
    rv.signedKey (rv.signed 8 sel.toNat) < rv.signedKey 0 ↔ ¬sel < 128 :=
  (show ∀ i : Fin 256, let b := UInt8.ofFin i
    (rv.signedKey (rv.signed 8 b.toNat) < rv.signedKey 0 ↔ ¬b < 128)
    by decide +kernel) sel.toFin

theorem Calls.many (code : Calls (loadLinked text 0) start byte segments writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (active : Tagged domain v w pc m tag) (other : tag ≠ 1) :
    ∃ n t, Tagged domain v t pc m tag ∧ Link.AtPC text domain s n (start+140) t m := by
  have step := code.one rv w
  have ne : w 10 ≠ (put w 11 (rv.plus 0 1)) 11 := by
    rw [active.count]
    exact fun eq => other (UInt8.toNat_inj.mp eq)
  rw [if_pos ne] at step
  exact ⟨_, _, active.set 11 _ (.inl rfl), hit.then_tail image (by decide) step⟩

theorem Calls.oneSelector (code : Calls (loadLinked text 0) start byte segments writer)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (active : Tagged domain v w pc m 1)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain len p)
    (input : OperandReader (v 11) p len m (sel::bs)) :
    ∃ n t, Tagged domain v t pc m 1 ∧
      Link.AtPC text domain s n (if sel < 128 then start+124 else start+140) t m := by
  have first := code.one rv w
  have eq : w 10 = (put w 11 (rv.plus 0 1)) 11 := active.count
  rw [if_neg (show ¬w 10 ≠ (put w 11 (rv.plus 0 1)) 11 from fun ne => ne eq)] at first
  have go := hit.then_tail image (by decide) first
  let z := put w 11 (rv.plus 0 1)
  let i := len-(sel::bs).length
  let u := put (put z 12 len) 11 i
  have zrd : z 18 = v 11 := active.reader
  have urd : u 18 = v 11 := active.reader
  have := input.room
  have := input.remaining
  have bound : i < len := by unfold i; simp only [List.length_cons] at *; omega
  have size : Link.AtPC text domain s (fuel+2+3) (start+120) u m := by
    apply go.then_segment image (by decide)
    change Link.Reaches _ (runSegment _ rv 3 _ z) _ _
    rw [code.remaining, zrd,
      show rv.plus (v 11) 8 = v 11+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j lo hi => header j (by omega) (by omega)) input.size ?_
    refine Link.Reaches.load (fun j lo hi => header j (by omega) (by omega)) input.pos ?_
    dsimp only
    rw [if_neg (Nat.not_le_of_lt bound)]
    exact .tail _ _ _ _
  have := input.range
  let q := rv.plus p i
  let t := put (put (put u 12 p) 11 q) 11 (rv.signed 8 sel.toNat)
  have live : Tagged domain v t pc m 1 := by
    unfold t u z
    iterate 6 refine Tagged.set ?_ _ _ (by decide)
    exact active
  refine ⟨fuel+2+3+4, t, live, ?_⟩
  apply size.then_segment image (by decide)
  rw [code.peek, urd, show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j lo hi => header j lo (by omega)) input.data ?_
  have ptr : rv.plus (rv.plus p (u 11)) 0 = p + i := by
    change rv.plus (rv.plus p i) 0 = _
    rw [show rv.plus p i = p + i from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ptr]
  refine Link.Reaches.load (fun j lo hi => wire j (by omega) (by omega)) input.head ?_
  dsimp only
  by_cases scalar : sel < 128
  · rw [if_neg (mt (sign sel).mp (fun ne => ne scalar)), if_pos scalar]
    exact .tail _ _ _ _
  rw [if_pos ((sign sel).mpr scalar), if_neg scalar]
  exact .tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Join
