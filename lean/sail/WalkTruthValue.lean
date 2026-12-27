import WalkTruthBytes

/-! Test the loaded condition. A zero selector or an empty span
  goes directly to the false-arm stores without reading a byte. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}

def Decision (text : List Nat) (domain : Nat → Prop) (s : Cpu) (w : Registers)
    (m : RAM) (start : Nat) (answer : Option Bool) :=
  ∃ fuel t, Preserved w t ∧ match answer with
    | none => Link.AtPC text domain s fuel (start+63) t m
    | some b =>
      (b = false ∧ Link.AtPC text domain s fuel (start+519) t m) ∨
      (t 10 = bit b ∧ Link.AtPC text domain s fuel (start+508) t m)

theorem Decision.before {answer : Option Bool}
    (result : Decision text domain s t m start answer) (held : Preserved w t) :
    Decision text domain s w m start answer := by
  obtain ⟨n, u, saved, hit⟩ := result
  exact ⟨n, u, held.trans saved, hit⟩

private theorem alwaysFalse (sel : UInt8) :
    rv.mask sel.toNat 240 = 32 ↔ (decide (sel.toNat < 32) || decide (sel.toNat ≥ 48)) = false :=
  (show ∀ i : Fin 256, rv.mask i.val 240 = 32 ↔
    (decide (i.val < 32) || decide (i.val ≥ 48)) = false by decide +kernel) sel.toFin

theorem TruthCode.testSpan (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+499) w m)
    (value : SourceOp.Borrow domain m p bs) (room : w 2+72 ≤ 2^64)
    (stack : Mapped domain 16 (w 2+56)) (ptr : readLE m 8 (w 2+56) = p)
    (size : w 11 = bs.length) :
    Decision text domain s w m start (some (bs.any (· != 0))) := by
  have step := code.empty w
  rw [size] at step
  cases bs with
  | nil =>
    rw [List.length_nil, if_pos rfl] at step
    exact ⟨_, _, .refl _, .inl ⟨rfl, hit.then_tail image (by decide) step⟩⟩
  | cons b bs =>
    rw [if_neg (by simp)] at step
    have next := hit.then_tail image (by decide) step
    let t := put (put (put w 10 0) 12 p) 11 (p+(b::bs).length)
    have read : Link.AtPC text domain s (fuel+1+3) (start+503) t m := by
      apply next.then_segment image (by decide)
      rw [code.init, size, show rv.plus (w 2) 56 = w 2+56 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => stack k lo (by omega)) ptr ?_
      rw [show rv.plus p (b::bs).length = p+(b::bs).length from Nat.mod_eq_of_lt value.room]
      exact Link.Reaches.tail _ _ _ _
    have held : Preserved w t := by
      unfold t
      iterate 3 refine Preserved.trans ?_ (.put_reg _ _ _ (by decide))
      exact .refl _
    obtain ⟨_, _, kept, test, done⟩ := code.bytes (acc := false) image read value rfl rfl rfl
    exact ⟨_, _, held.trans kept, .inr ⟨by simpa using test, done⟩⟩

theorem TruthCode.value (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+496) w m)
    (value : SourceOp.Borrow domain m p bs) (room : w 2+72 ≤ 2^64)
    (stack : Mapped domain 16 (w 2+56)) (ptr : readLE m 8 (w 2+56) = p)
    (size : w 11 = bs.length) (field : w 9 = sel.toNat) :
    Decision text domain s w m start
      (some (if decide (sel.toNat < 32) || decide (sel.toNat ≥ 48) then bs.any (· != 0)
        else false)) := by
  let t := put (put w 10 (rv.mask (w 9) 240)) 12 (rv.plus 0 32)
  have held : Preserved w t := (Preserved.put_reg w 10 _ rfl).trans (.put_reg _ _ _ rfl)
  have step := code.zero rv w
  dsimp only at step
  have eq : t 10 = t 12 ↔ (decide (sel.toNat < 32) || decide (sel.toNat ≥ 48)) = false := by
    change rv.mask (w 9) 240 = 32 ↔ _
    rw [field, alwaysFalse]
  split
  · rename_i yes
    rw [if_neg (by rw [eq, yes]; decide)] at step
    exact (code.testSpan image (hit.then_tail image (by decide) step)
      value room stack ptr size).before held
  rename_i no
  rw [if_pos (eq.mpr (Bool.eq_false_iff.mpr no))] at step
  exact ⟨_, _, held, .inl ⟨rfl, hit.then_tail image (by decide) step⟩⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
