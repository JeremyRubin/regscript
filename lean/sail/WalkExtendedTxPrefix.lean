import WalkUnaryRoute
import WalkExtendedReader

/-! The selector in row 4 names the TXGET field. Both execution and
preflight advance past it exactly once, before entering rs_extension. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc p len start ext byte take : Nat}
  {bs : List UInt8} {b kind : UInt8}

theorem selectedTx (family : b.toNat / 16 = 13)
    (row : hi kind = 4) (tail : Bytes) : Extensions.opcode b (kind::tail) = some .txGet := by
  have eq : Extensions.opcode b [0x40] = some .txGet :=
    (show ∀ i : Fin 256, i.val / 16 = 13 → Extensions.opcode (UInt8.ofFin i) [0x40] = some .txGet by
      decide +kernel) b.toFin family
  have kindRow : ¬(0x38 ≤ kind ∧ kind ≤ 0x3e) ∧ kind / 16 = 4 :=
    (show ∀ i : Fin 256, let t := UInt8.ofFin i
       hi t = 4 → ¬(0x38 ≤ t ∧ t ≤ 0x3e) ∧ t / 16 = 4 by decide +kernel) kind.toFin row
  rw [← eq]
  unfold Extensions.opcode
  simp only [family, ↓reduceIte, List.head?_cons, kindRow.1, kindRow.2]
  rfl

theorem txSite (row : hi kind = 4) : destination kind = 46 :=
  (show ∀ i : Fin 256, let x := UInt8.ofFin i
    hi x = 4 → destination x = 46 by decide +kernel) kind.toFin row

theorem txArgs (code : Unary.Code (loadLinked text 0) start) (image : Link.Image text)
    (row : hi kind = 4) (prepared : Unary.Consumed text domain s v pc start b kind p len bs m)
    (h : Caller domain v pc p len) :
    ∃ n r c, Frame domain v pc r c ∧ Outside v c m ∧ OperandReader (v 12) p len c bs ∧
      r 8 = v 11 ∧ r 10 = v 10 ∧ r 11 = v 12 ∧ r 12 = kind.toNat ∧ r 13 = b.toNat%16 ∧
      Link.AtPC text domain s n (start+151) r c := by
  obtain ⟨n,w,frame,same,input,mode,tag,machine,_,rd,dst,_,hit⟩ := prepared
  have site : Unary.offset kind = 426 :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      hi x = 4 → Unary.offset x = 426 by decide +kernel) kind.toFin row
  rw [site] at hit
  have next := hit.then_tail image (by decide) (code.tx rv w)
  have held : Frame domain v pc (Unary.txArgs rv w) (Unary.slot v len kind bs m) :=
    (frame.write 11 _ (by decide)).write 12 _ (by decide)
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have selector : rv.plus (w 9) 0 = kind.toNat := by
    rw [tag]; exact Nat.mod_eq_of_lt (by have := kind.toNat_lt; omega)
  exact ⟨_,_,_,held,same,input,mode,machine,reader,selector,dst.trans (lo_eq b),next⟩

theorem Reader.txScan (r : Reader text start ext byte take)
    (code : Unary.Code (loadLinked text 0) start)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat/16 = 13) (row : hi kind = 4)
    (prepared : Unary.Consumed text domain s v pc start b kind p len bs m)
    (h : Caller domain v pc p len) (scan : v 11 ≠ 0) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b (kind::bs)) := by
  obtain ⟨_,_,_,frame,same,input,mode,_,rd,tag,dst,hit⟩ := txArgs code r.exit_.image row prepared h
  obtain ⟨_,_,_,_,live,_,out,done⟩ :=
    r.dispatch r.route hit frame h input same rd tag dst (by omega) mode scan (.inr (.inl row))
  rw [txSite row] at done
  rw [physical dir current depth (selectedTx family row _)]
  exact r.tx r.simple done live out row

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
