import ExecStreamState

/-! Run every well-framed stream header to the shared state lookup with
  its exact width, mode, segment count and framing bit. -/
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

private theorem Cursor.inlineCount (h : Cursor domain v w pc p len a m bs)
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+442) w a)
    (fields : Metadata v a 160 width_ 0 framed) (size : w 10 = y.toNat) :
    Parsed text domain s v pc p len start m bs (pack 160 width_ (y.toNat%128) framed 2) := by
  have eq : rv.mask y.toNat 127 = y.toNat%128 ∧ rv.byte (y.toNat%128) = y.toNat%128 :=
    (show ∀ i : Fin 256, rv.mask i.val 127 = i.val%128 ∧ rv.byte (i.val%128) = i.val%128
      by decide +kernel) y.toFin
  have next : Link.AtPC text domain s (fuel+3) (start+43) (put w 10 (y.toNat%128))
      (storeLE a 1 (base v+1238) (y.toNat%128)) := by
    apply hit.then_segment image (by decide)
    rw [code.normal, size, eq.1, h.addr (pos := 1238) (by decide)]
    dsimp only
    rw [eq.2]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  exact ((h.temp 10 _ (.inl rfl)).store _ (by decide) (by decide)).finish code image next
    (fields.setCount (n := y.toNat%128) (by omega)) rfl

private theorem Cursor.longCount (h : Cursor domain v w pc p len a m (b::bs))
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+246) w a)
    (fields : Metadata v a z.toNat width_ count framed) (min : 6 ≤ b.toNat) :
    Parsed text domain s v pc p len start m bs (pack z width_ b.toNat framed 4) := by
  obtain ⟨n, q, c, live, field, keep, back⟩ := h.read code.large leaf hit (by decide) (by decide)
  let u := put (put q 10 b.toNat) 11 (rv.plus 0 5)
  have next : Link.AtPC text domain s (n+3) (start+43) u c := by
    apply back.then_segment leaf.toImage (by decide)
    rw [code.long, live.addr (pos := 1238) (by decide)]
    refine Link.Reaches.load (live.local (by decide)) field ?_
    dsimp only
    rw [show rv.plus 0 5 = 5 from rfl, if_pos (by omega)]
    exact Link.Reaches.tail _ _ _ _
  apply ((live.temp 10 _ (.inl rfl)).temp 11 _ (.inl rfl)).finish code leaf.toImage next _ rfl
  rw [flag_pack]
  exact ⟨(keep 1236 (by decide) (by decide)).trans fields.modeByte,
    (keep 1237 (by decide) (by decide)).trans fields.output, field,
    (keep 1239 (by decide) (by decide)).trans fields.framing⟩

theorem Cursor.decode (h : Cursor domain v w pc p len a m (xs++bs))
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+28) w a) (wire : Encoding xs f) :
    Parsed text domain s v pc p len start m bs f := by
  cases wire with
  | direct x fast =>
    obtain ⟨_, _, _, h, fields, size, next⟩ := (Cursor.headerFields (x := x) h code leaf hit)
    rw [if_neg (by omega)] at next
    exact h.finish code leaf.toImage next fields size
  | counted x y slow normal =>
    obtain ⟨_, _, _, h, fields, _, next⟩ := (Cursor.headerFields (x := x) h code leaf hit)
    rw [if_pos (by omega)] at next
    rw [Nat.mod_eq_of_lt slow, Nat.div_eq_of_lt slow] at fields
    unfold simple at normal
    obtain ⟨_, _, _, h, fields, _, size, next⟩ := h.choose (y := y) code leaf next fields (by omega)
    rw [if_pos normal] at next
    exact h.inlineCount code leaf.toImage next fields size
  | state x y z slow extra limit ok small =>
    obtain ⟨_, _, _, h, fields, _, next⟩ := (Cursor.headerFields (x := x) h code leaf hit)
    rw [if_pos (by omega)] at next
    rw [Nat.mod_eq_of_lt slow, Nat.div_eq_of_lt slow] at fields
    obtain ⟨_, _, _, h, fields, tag, _, next⟩ := h.choose code leaf next fields limit
    unfold simple at extra
    rw [if_neg extra] at next
    obtain ⟨_, _, _, h, fields, tag, next⟩ := h.selectState code leaf next fields tag ok
    obtain ⟨_, _, _, h, fields, size, next⟩ := h.shortCount code leaf.toImage next fields tag extra limit
    rw [if_pos (by omega)] at next
    apply h.finish code leaf.toImage next _ size
    rw [flag_pack]
    exact fields
  | long x y z b slow extra limit ok large min =>
    obtain ⟨_, _, _, h, fields, _, next⟩ := (Cursor.headerFields (x := x) h code leaf hit)
    rw [if_pos (by omega)] at next
    rw [Nat.mod_eq_of_lt slow, Nat.div_eq_of_lt slow] at fields
    obtain ⟨_, _, _, h, fields, tag, _, next⟩ := h.choose code leaf next fields limit
    unfold simple at extra
    rw [if_neg extra] at next
    obtain ⟨_, _, _, h, fields, tag, next⟩ := h.selectState code leaf next fields tag ok
    obtain ⟨_, _, _, h, fields, _, next⟩ := h.shortCount code leaf.toImage next fields tag extra limit
    rw [if_neg (by omega)] at next
    exact h.longCount code leaf next fields min

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
