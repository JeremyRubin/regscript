import ExecStreamMeta

/-! The explicit state byte reserves the IV for the implicit finalize
  encoding. An update has no truncation width. -/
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

theorem Cursor.selectState (h : Cursor domain v w pc p len a m (z::bs))
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+228) w a)
    (fields : Metadata v a 160 (x.toNat+1) 0 framed) (tag : Field v a 1240 y.toNat)
    (ok : allowed x z) :
    ∃ n t c, Cursor domain v t pc p len c m bs ∧
      Metadata v c z.toNat (x.toNat+1) 0 framed ∧ Field v c 1240 y.toNat ∧
      Link.AtPC text domain s n (start+240) t c := by
  obtain ⟨n, u, r, live, mode, keep, back⟩ :=
    h.read code.state leaf hit (by decide) (by decide)
  let q := put (put u 10 (rv.signed 8 z.toNat)) 11 (rv.plus 0 (2^64-96))
  have valid : z ≠ 160 := by
    rintro rfl
    exact (by decide : ¬ ((160 : UInt8) &&& 127 ≠ 32)) ok
  have checks : rv.signed 8 z.toNat ≠ rv.plus 0 (2^64-96) ∧
      (rv.signedKey (rv.signed 8 z.toNat) < rv.signedKey 0 ↔ ¬ z < 128) :=
    (show ∀ i : Fin 256, UInt8.ofFin i ≠ 160 →
      rv.signed 8 i.val ≠ rv.plus 0 (2^64-96) ∧
      (rv.signedKey (rv.signed 8 i.val) < rv.signedKey 0 ↔ ¬ UInt8.ofFin i < 128)
      by decide +kernel) z.toFin valid
  have next : Link.AtPC text domain s (n+3) (start+236) q r := by
    apply back.then_segment leaf.toImage (by decide)
    rw [code.iv, live.addr (pos := 1236) (by decide)]
    refine Link.Reaches.load (live.local (by decide)) mode ?_
    dsimp only
    rw [if_neg checks.1]
    exact Link.Reaches.tail _ _ _ _
  have reader : Cursor domain v q pc p len r m bs :=
    (live.temp 10 _ (.inl rfl)).temp 11 _ (.inl rfl)
  have saved := (keep 1240 (by decide) (by decide)).trans tag
  have data : Metadata v r z.toNat (x.toNat+1) 0 framed :=
    ⟨mode, (keep 1237 (by decide) (by decide)).trans fields.output,
      (keep 1238 (by decide) (by decide)).trans fields.entries,
      (keep 1239 (by decide) (by decide)).trans fields.framing⟩
  have sign := code.sign rv q
  rw [show q 10 = rv.signed 8 z.toNat from rfl] at sign
  by_cases update : z < 128
  · rw [if_neg (fun lt => checks.2.mp lt update)] at sign
    have first := next.then_tail leaf.toImage (by decide) sign
    have zero : x.toNat = 0 := by simpa [allowed, update] using ok
    refine ⟨n+3+1+3, _, r, (reader.temp 10 (x.toNat+1) (.inl rfl)).temp 11 1 (.inl rfl),
      data, saved, ?_⟩
    apply first.then_segment leaf.toImage (by decide)
    rw [code.update, reader.addr (pos := 1237) (by decide)]
    refine Link.Reaches.load (reader.local (by decide)) data.output ?_
    dsimp only
    rw [if_neg (by rw [zero]; decide)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (checks.2.mpr update)] at sign
  exact ⟨_, q, r, reader, data, saved, next.then_tail leaf.toImage (by decide) sign⟩

theorem Metadata.setCount {mode n : Nat} (h : Metadata v a mode width_ count framed)
    (small : n < 256) :
    Metadata v (storeLE a 1 (base v+1238) n) mode width_ n framed := by
  exact ⟨(read_disjoint _ _ _ _ _ _ (by omega)).trans h.modeByte,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans h.output, read_store _ _ _ _ small,
    (read_disjoint _ _ _ _ _ _ (by omega)).trans h.framing⟩

theorem Cursor.shortCount (h : Cursor domain v w pc p len a m bs)
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+240) w a)
    (fields : Metadata v a z.toNat width_ 0 framed) (tag : Field v a 1240 y.toNat)
    (extra : ¬ simple y) (limit : y.toNat ≤ 199) :
    ∃ n t c, Cursor domain v t pc p len c m bs ∧
      Metadata v c z.toNat width_ (y.toNat%8-1) framed ∧ t 10 = y.toNat%8-1 ∧
      Link.AtPC text domain s n (if y.toNat%8-1 ≠ 6 then start+43 else start+246) t c := by
  have valid : 0 < y.toNat%8 := by unfold simple at extra; omega
  have eq : short rv y.toNat = y.toNat%8-1 ∧ rv.byte (short rv y.toNat) = y.toNat%8-1 :=
    (show ∀ i : Fin 256, 0 < i.val%8 →
      short rv i.val = i.val%8-1 ∧ rv.byte (short rv i.val) = i.val%8-1
      by decide +kernel) y.toFin valid
  let q := put (put (put (put w 10 y.toNat) 10 (rv.mask y.toNat 7)) 10 (y.toNat%8-1)) 11 6
  have next : Cursor domain v q pc p len a m bs := by
    unfold q
    iterate 4 refine Cursor.temp ?_ _ _ (.inl rfl)
    exact h
  refine ⟨fuel+6, q, _, next.store (y.toNat%8-1) (pos := 1238) (by decide) (by decide),
    fields.setCount (by omega), rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.simple, h.addr (pos := 1240) (by decide), h.addr (pos := 1238) (by decide)]
  refine Link.Reaches.load (h.local (by decide)) tag ?_
  dsimp only
  rw [eq.2, eq.1, show rv.plus 0 6 = 6 from rfl]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
