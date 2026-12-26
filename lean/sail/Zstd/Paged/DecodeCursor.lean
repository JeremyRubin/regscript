import Zstd.Paged.DecodePacket

/-! On a successful scheduled prefix the final cursor loads point to
    the first block, and Output.tape points just past CompactSize. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open RVPrefix
variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix}

private theorem finalStores {cursor out data len : Nat} (m : RAM)
    (apart : cursor+16 ≤ out) (fits : data+len < 2^64)
    (tape : Nat) (bound : tape ≤ data) :
    let a := storeLE (storeLE (storeLE m 8 cursor data) 8 (cursor+8) len) 8 out tape
    readLE a 8 out = tape ∧ readLE a 8 cursor = data ∧ readLE a 8 (cursor+8) = len := by
  intro a
  refine ⟨read_store _ _ _ _ (by omega),?_,?_⟩
  · refine Eq.trans (read_same _ _ ?_) (read_store m _ _ _ (by omega))
    intro i lo hi
    unfold a
    rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans (read_same _ _ ?_) (read_store (storeLE m 8 cursor data) _ _ _ (by omega))
  exact fun i lo hi => store_outside _ _ _ _ _ (by omega)

theorem Packet.cursor (pkt : Packet body (v 14) p) (ctx : Context domain mode v w)
    (source : Input domain mode v m body) (nz : v 11 ≠ 0) (a : RAM) :
    let mem := parsed v w a body
    readLE mem 8 (w 13+16) = v 11+5 ∧ readLE mem 8 (base w+136) = v 11+5+p.tape.length ∧
      readLE mem 8 (base w+144) = p.payload.length := by
  have cap := ctx.cap
  unfold Capacity at cap
  obtain ⟨b,c,d,e,val,shape⟩ := pkt.shape
  have := pkt.length
  have := source.endPtr
  have := ctx.top
  have := ctx.bounds
  have limit := pkt.bound
  dsimp only [parsed]
  rw [events.eq_def, if_neg nz, if_neg (by omega), shape]
  dsimp only
  rw [show (254 : Byte).toNat = 254 by rfl,tagEvents, if_neg (by decide), if_neg (by decide),
    lengthEvents, val, checkedEvents, if_neg (by omega), if_neg (by omega), scheduleEvents]
  rw [← pkt.tape, List.length_append, if_neg (by omega), Nat.add_sub_cancel_left]
  simp only [applyStores]
  split <;> exact finalStores _ (by omega) (by omega) _ (by omega)

theorem Packet.bytes (pkt : Packet body (v 14) p) (call : Call domain mode v m w a)
    (source : Input domain mode v m body) (nz : v 11 ≠ 0)
    (intact : ∀ i, v 2 ≤ i → z i = a i) :
    ∀ i b, (p.tape ++ p.payload)[i]? = some b → (z (v 11+5 + i)).toNat = b.toNat := by
  intro i b mem
  have := pkt.length
  have := (List.getElem?_eq_some_iff.mp mem).choose
  rw [List.length_append] at this
  have := source.above nz
  rw [intact _ (by omega), call.outside _ (.inr (by omega))
    (fun plan => by have := source.apart nz plan; omega),
    show v 11+5 + i = v 11+(i+5) by omega]
  apply source.bytes nz
  obtain ⟨_,_,_,_,_,eq⟩ := pkt.shape
  rw [eq]
  exact mem

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
