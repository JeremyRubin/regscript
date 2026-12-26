import InputReserveDeclaration
import InputReserveHeaderLinked

/-! Read the declaration of an arbitrary backed binary program. In
  particular an empty descriptor fails through rs_byte. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

namespace Reservation

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {w t u : Registers}
  {fuel f src len pos off h n : Nat} {b : UInt8} {bs : List UInt8} {v : Option Nat}

def readerRAM (m : RAM) (f src len : Nat) :=
  storeLE (storeLE (storeLE m 8 (f+24) src) 8 (f+32) len) 8 (f+40) 0

theorem readerRAM.keep : Changes f m (readerRAM m f src len) := by
  intro i away
  unfold readerRAM
  iterate 3 rw [store_outside _ _ _ _ _ (by omega)]

theorem readerRAM.data (h : Access domain f src bs.length)
    (ptr : src < 2^64) (size : bs.length < 2^64) (endPtr : src+bs.length ≤ 2^64)
    (byte : ∀ i x, bs[i]? = some x → readLE m 1 (src + i) = x.toNat) :
    OperandReader (f+24) src bs.length (readerRAM m f src bs.length) bs := by
  have := h.room
  have := h.apart
  refine ⟨by omega, endPtr, by omega, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  · unfold readerRAM
    iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ ptr
  · unfold readerRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ size
  · rw [Nat.sub_self]
    exact read_store _ _ _ _ (by decide)
  intro i x eq
  have : i < bs.length := (List.getElem?_eq_some_iff.mp eq).choose
  rw [Nat.sub_self, Nat.add_zero]
  exact (read_same _ _ fun k lo hi => readerRAM.keep k (by omega)).trans (byte i x eq)

theorem parse
    (hit : Link.AtPC text domain s fuel (48+72) w m)
    (access : Access domain f src bs.length) (ctx : Constants f w)
    (ptr : w 11 = src) (size : w 12 = bs.length)
    (endPtr : src+bs.length ≤ 2^64) (byte : ∀ i x, bs[i]? = some x → readLE m 1 (src + i) = x.toNat) :
    Parsed domain s f w m (RVReserve.amount (bs.map UInt8.toFin)) := by
  have := access.room
  have addr (k : Nat) (small : k ≤ 40) : rv.plus f k = f+k :=
    Nat.mod_eq_of_lt (by omega)
  let a := readerRAM m f src bs.length
  have next : Link.AtPC text domain s (fuel+3) (48+75) w a := by
    apply hit.then_segment verifier_image (k := 3) (by decide)
    have c : HeaderCode (loadLinked text 0) := header_code
    rw [c.start, ctx.sp, ptr, size, addr 24 (by decide), addr 32 (by decide), addr 40 (by decide)]
    iterate 3 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have reader := readerRAM.data access (ptr ▸ authWord hit 11 (by decide))
    (size ▸ authWord hit 12 (by decide)) endPtr byte
  refine Parsed.before (t := w) (a := a) ?_ Held.refl readerRAM.keep
  cases bs with
  | nil =>
    exact header_code.tagArgs.empty header_code.tagCall header_code.tagOK next access ctx.sp reader
  | cons b tail =>
    obtain ⟨t, z, live, held, _, same, tailReader, tag, _⟩ :=
      header_code.tagArgs.byte header_code.tagCall header_code.tagOK next access ctx.sp reader (by decide)
    exact (header_code.tagRun (b := b) live access (ctx.keep held) tag tailReader).before held same

end Reservation

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
