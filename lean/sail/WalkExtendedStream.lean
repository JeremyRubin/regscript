import WalkExtendedStreamMeta

/-! The high three bits of the first byte give the inline count.
When they are zero, the width survives the optional state reads. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

private def initialized (v : Registers) (x : UInt8) (a : RAM) :=
  let c := storeLE a 1 (buf v 1236) (rv.byte (rv.plus 0 160))
  let c := storeLE c 1 (buf v 1237) (rv.byte (width rv x.toNat))
  let c := storeLE c 1 (buf v 1238) (rv.byte (rv.right x.toNat 5))
  storeLE c 1 (buf v 1239) (rv.byte 0)

private theorem initialized.width_eq (x : UInt8) (small : x.toNat < 32) :
    readLE (initialized v x a) 1 (buf v 1237) = x.toNat+1 := by
  have eq : rv.byte (width rv x.toNat) = x.toNat+1 :=
    (show ∀ i : Fin 256, i.val < 32 → rv.byte (width rv i.val) = i.val+1
      by decide +kernel) x.toFin small
  unfold initialized
  rw [read_disjoint _ _ _ _ _ _ (by unfold buf; omega),
    read_disjoint _ _ _ _ _ _ (by unfold buf; omega), eq]
  exact read_store _ _ _ _ (by omega)

private theorem initialized.live (h : Scan domain v u w pc p len start a m bs) (x : UInt8) :
    Scan domain v u (initialRegs rv w x.toNat) pc p len start (initialized v x a) m bs := by
  have keep (op : Alu) : Scan domain v u (initialRegs op w x.toNat) pc p len start a m bs := by
    unfold initialRegs
    iterate 5 refine Scan.write ?_ _ _ rfl
    exact h
  exact ((((keep rv).store _ (pos := 1236) (by decide)).store _ (pos := 1237) (by decide)).store _
    (pos := 1238) (by decide)).store _ (pos := 1239) (by decide)

private theorem Shared.fields (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+31) w a)
    (h : Scan domain v u w pc p len start a m bs)
    (field : readLE a 1 (buf v 1240) = b.toNat) :
    Link.AtPC text domain s (fuel+10)
      (if b.toNat/32 = 0 then ext+186 else ext+41) (initialRegs rv w b.toNat) (initialized v b a) := by
  apply hit.then_segment r.exit_.image (by decide)
  rw [code.fields, h.addr (pos := 1240) (by decide), h.addr (pos := 1236) (by decide),
    h.addr (pos := 1237) (by decide), h.addr (pos := 1238) (by decide),
    h.addr (pos := 1239) (by decide)]
  refine Link.Reaches.load (h.local (by decide)) field ?_
  dsimp only
  iterate 4 refine Link.Reaches.store rfl ?_
  have eq : rv.right b.toNat 5 = b.toNat/32 := Nat.shiftRight_eq_div_pow _ 5
  by_cases zero : b.toNat/32 = 0
  · rw [if_pos (eq.trans zero), if_pos zero]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg (fun h => zero (eq.symm.trans h)), if_neg zero]
  exact Link.Reaches.tail _ _ _ _

theorem Shared.streamScan (r : Shared text start ext byte take)
    (code : Stream (loadLinked text 0) ext byte)
    (hit : Link.AtPC text domain s fuel (ext+26) w a)
    (h : Scan domain v u w pc p len start a m bs) :
    OperandStep text domain s v pc p len m (Extensions.Opcode.stream.frame k bs) := by
  rw [stream_eq]
  have read := r.read code.header (.inl rfl) (by decide) hit h
  cases bs with
  | nil => exact read
  | cons x xs =>
    obtain ⟨n, t, c, live, field, _, back⟩ := read
    have next := r.fields code back live field
    have scan := initialized.live live x
    rw [streamBytes]
    apply step
    split
    · rw [if_neg (by omega)] at next
      have count : initialRegs rv t x.toNat 10 = x.toNat/32 := Nat.shiftRight_eq_div_pow _ 5
      exact r.consume code next scan count (by have := x.toNat_lt; omega)
    rw [if_pos (by omega)] at next
    exact r.metadata code next scan (initialized.width_eq x (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
