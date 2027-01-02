import WalkExecConstantTag

/-! Recover the seven fixed strings and seven streaming contexts from
the two halves of the SPECSTR selector row. The high bit selects the
context table and the low three bits select the row. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM} {text : List Nat}
  {pc p len start policy fuel : Nat} {b tag : UInt8} {rest : List UInt8}

def specIndex (tag : UInt8) := if 56 ≤ tag.toNat then tag.toNat - 40 else tag.toNat - 48

private theorem specBounds (tag : UInt8) (valid : 48 ≤ tag.toNat ∧ tag.toNat ≤ 63) :
    Constant.specId rv (lo tag) = specIndex tag ∧
    (rv.plus 0 6 < rv.plus (specIndex tag) (2^64-16) ↔
      ¬(56 ≤ tag.toNat ∧ tag.toNat ≤ 62)) := by
  let i : Fin 16 := ⟨tag.toNat - 48, by omega⟩
  have eq : tag = (i.val + 48).toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [i] <;> omega
  rw [eq]
  exact (show ∀ j : Fin 16, let x := (j.val + 48).toUInt8
    Constant.specId rv (lo x) = specIndex x ∧
      (rv.plus 0 6 < rv.plus (specIndex x) (2^64-16) ↔ ¬(56 ≤ x.toNat ∧ x.toNat ≤ 62))
    by decide +kernel) i

private theorem selected (op : Alu) (frame : Frame domain v pc w m) :
    let u := Constant.selector op w
    Frame domain v pc u m ∧ u 12 = Constant.specId op (w 11) ∧
      u 15 = op.plus 0 6 ∧ u 11 = op.plus (Constant.specId op (w 11)) (2^64-16) ∧
      u 13 = w 13 ∧ u 19 = w 19 ∧ u 10 = w 10 ∧ u 8 = w 8 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold Constant.selector
  iterate 6 refine Frame.write ?_ _ _ (by decide)
  exact frame

theorem ConstantCode.readID (code : ConstantCode text start policy)
    (caller : Caller domain v pc p len)
    (hit : AtHandler text domain s start pc v (fetched v p len b (tag::rest)) m (handler b))
    (input : OperandReader (v 12) p len m (tag::rest)) (execute : v 11 = 0)
    (room : (b::tag::rest).length ≤ len) (family : b.toNat / 16 = 13)
    (valid : 48 ≤ tag.toNat ∧ tag.toNat ≤ 63) :
    ∃ a, Outside v a m ∧ OperandReader (v 12) p len a rest ∧
      ∃ k t, Frame domain v pc t a ∧ t 13 = lo b ∧ t 19 = v 10 ∧ t 10 = v 10 ∧
        t 12 = specIndex tag ∧ t 8 = 0 ∧
        Link.AtPC text domain s k
          (if 56 ≤ tag.toNat ∧ tag.toNat ≤ 62 then start+371 else start+434) t a := by
  obtain ⟨_, _, r⟩ := code.read
  have image := r.leaf.toImage
  have first := code.unary.peek image family hit caller input room
  obtain ⟨n,t,frame,away,rest',mode,_,machine,low,_,dst,saved,next⟩ :=
    code.unary.consume image first caller input room (by omega)
  rw [Unary.offset, if_neg (by omega)] at next
  obtain ⟨id,bounds⟩ := specBounds tag valid
  obtain ⟨live, index, six, test, dest, held, state, exec⟩ := selected rv frame
  rw [low,id] at index test
  have check := r.code.classify rv t
  dsimp only at check
  rw [six, test] at check
  simp only [bounds, ite_not] at check
  refine ⟨_, away, rest', n+7, _, live, dest.trans dst, held.trans saved, state.trans machine,
    index, exec.trans (mode.trans execute), ?_⟩
  by_cases initial : 56 ≤ tag.toNat ∧ tag.toNat ≤ 62
  · rw [if_pos initial] at check ⊢
    exact next.then_tail image (by decide) check
  rw [if_neg initial] at check ⊢
  exact next.then_tail image (by decide) check

theorem ConstantCode.string (code : ConstantCode text start policy)
    (hit : Link.AtPC text domain s fuel (start+434) w m)
    (frame : Frame domain v pc w m) (mode : w 8 = 0) (small : w 12 ≤ 6) :
    ∃ k t, Frame domain v pc t m ∧ t 13 = w 13 ∧ t 19 = w 19 ∧ t 12 = w 12 ∧
      Link.AtPC text domain s k (start+440) t m := by
  obtain ⟨_, _, r⟩ := code.read
  have test := r.code.standard rv w
  dsimp only at test
  rw [if_neg (fun h => h mode)] at test
  have first := hit.then_tail r.leaf.toImage (by decide) test
  have last := code.bound rv (Constant.identify rv w (w 12))
  dsimp only at last
  rw [show Constant.identify rv w (w 12) 12 = w 12 from rfl,
    if_neg (show ¬rv.plus 0 6 < w 12 from Nat.not_lt_of_le small)] at last
  have done := first.then_tail r.leaf.toImage (by decide) last
  refine ⟨_, put (Constant.identify rv w (w 12)) 11 (rv.plus 0 6), ?_, rfl, rfl, rfl, done⟩
  unfold Constant.identify
  iterate 4 refine Frame.write ?_ _ _ (by decide)
  exact frame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
