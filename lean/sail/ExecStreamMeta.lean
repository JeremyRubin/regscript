import ExecStreamHeader

/-! The metadata byte selects the framing bit and either supplies the
  count or introduces the explicit state selector. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Extended Extensions StreamingSha

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start byte fuel site pos off : Nat}
  {bs rest xs : Bytes} {x y z b : UInt8} {f : Fields}
  {width_ count : Nat} {framed : Bool}

theorem Cursor.choose (h : Cursor domain v w pc p len a m (y::bs))
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+213) w a)
    (fields : Metadata v a 160 width_ 0 false) (valid : y.toNat ≤ 199) :
    ∃ n t c, Cursor domain v t pc p len c m bs ∧
      Metadata v c 160 width_ 0 (decide (128 ≤ y.toNat)) ∧
      Field v c 1240 y.toNat ∧ t 10 = y.toNat ∧
      Link.AtPC text domain s n (if y.toNat = 0 ∨ 8 ≤ y.toNat ∧ y.toNat ≤ 192
        then start+442 else start+228) t c := by
  obtain ⟨n, u, r, live, field, keep, back⟩ :=
    h.read code.metadata leaf hit (by decide) (by decide)
  let q := put (put u 10 y.toNat) 11 (rv.plus 0 199)
  have next : Link.AtPC text domain s (n+3) (start+221) q r := by
    apply back.then_segment leaf.toImage (by decide)
    rw [code.limit, live.addr (pos := 1240) (by decide)]
    refine Link.Reaches.load (live.local (by decide)) field ?_
    dsimp only
    rw [show rv.plus 0 199 = 199 from rfl, if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let z := put q 11 (rv.right y.toNat 7)
  let c := storeLE r 1 (base v+1239) (rv.byte (rv.right y.toNat 7))
  have branch : Link.AtPC text domain s (n+3+3)
      (if y.toNat = 0 then start+442 else start+224) z c := by
    apply next.then_segment leaf.toImage (by decide)
    rw [code.flag, show q 10 = y.toNat from rfl, show q 2 = u 2 from rfl, live.addr (pos := 1239) (by decide)]
    refine Link.Reaches.store rfl ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have reader : Cursor domain v z pc p len c m bs :=
    (((live.temp 10 _ (.inl rfl)).temp 11 _ (.inl rfl)).temp 11 _ (.inl rfl)).store _
      (by decide) (by decide)
  have data : Metadata v c 160 width_ 0 (decide (128 ≤ y.toNat)) := by
    constructor <;> unfold Field c
    · rw [read_disjoint _ _ _ _ _ _ (by omega), keep 1236 (by decide) (by decide)]
      exact fields.modeByte
    · rw [read_disjoint _ _ _ _ _ _ (by omega), keep 1237 (by decide) (by decide)]
      exact fields.output
    · rw [read_disjoint _ _ _ _ _ _ (by omega), keep 1238 (by decide) (by decide)]
      exact fields.entries
    · have eq : rv.byte (rv.right y.toNat 7) = (decide (128 ≤ y.toNat)).toNat :=
        (show ∀ i : Fin 256, rv.byte (rv.right i.val 7) = (decide (128 ≤ i.val)).toNat
          by decide +kernel) y.toFin
      rw [eq]
      exact read_store _ _ _ _ (by cases decide (128 ≤ y.toNat) <;> decide)
  have tag : Field v c 1240 y.toNat :=
    (read_disjoint _ _ _ _ _ _ (by omega)).trans field
  by_cases zero : y.toNat = 0
  · rw [if_pos zero] at branch
    rw [if_pos (Or.inl zero)]
    exact ⟨_, z, c, reader, data, tag, rfl, branch⟩
  rw [if_neg zero] at branch
  have test := code.count rv z
  dsimp only at test
  rw [show z 10 = y.toNat from rfl] at test
  have range : rv.plus 0 184 ≥ adjusted rv y.toNat ↔ 8 ≤ y.toNat ∧ y.toNat ≤ 192 :=
    (show ∀ i : Fin 256, rv.plus 0 184 ≥ adjusted rv i.val ↔ 8 ≤ i.val ∧ i.val ≤ 192
      by decide +kernel) y.toFin
  simp only [zero, false_or]
  have ready := ((reader.temp 11 (rv.plus y.toNat (2^64-8)) (.inl rfl)).temp 11
    (adjusted rv y.toNat) (.inl rfl)).temp 12 (rv.plus 0 184) (.inl rfl)
  split <;> rename_i cond
  · rw [if_pos (range.mpr cond)] at test
    exact ⟨_, _, c, ready, data, tag, rfl, branch.then_tail leaf.toImage (by decide) test⟩
  rw [if_neg (fun le => cond (range.mp le))] at test
  exact ⟨_, _, c, ready, data, tag, rfl, branch.then_tail leaf.toImage (by decide) test⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
