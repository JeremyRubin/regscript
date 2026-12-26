import Zstd.Paged.DecodeOutput
import Zstd.Paged.DecodeStep

/-! From either paged public entry to the first block or an exact
    failure return. Decode.step consumes one loop iteration from here.
    The caller supplies the linked proof for the selected callee. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Admitted (mode : Mode) (v : Registers) (body : List Byte) :=
  mode.Admit v ∧ v 10 ≠ 0 ∧ v 13 ≠ 0 ∧ prefixResult (v 11) body = v 14

def Started (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM)
    (body : List Byte) (s : Cpu) :=
  ∃ w a p k r, Context domain mode v w ∧ Call domain mode v m w a ∧
    Parsed v w a body ∧ v 11 ≠ 0 ∧ Packet body (v 14) p ∧
    Loop w r (dataPtr v p) p.payload.length (blocks (v 14)) ∧
    Link.AtPC text domain s k (6589+64) r (startRAM v w a body)

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}

theorem fromEntry (entry : Ready s v (ptr mode.start)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Entry domain mode v)
    (space : mode = .plan → mode.Admit v → Table domain v)
    (room : mode.Admit v → 256 ≤ mode.stack v)
    (stack : mode.Admit v → Mapped domain 256 (mode.stack v-256))
    (source : mode.Admit v → Input domain mode v m body) :
    Link.ThroughFills text domain (fun back =>
      (¬Admitted mode v body ∧ ∃ z, Returned text domain v pc 0 z back) ∨
      Started domain mode v m body back) s := by
  apply (zstdPagedEntry entry ram link h space).map
  rintro back (⟨bad,done⟩ | ⟨_,w,a,call,hit⟩)
  · exact .inl ⟨fun good => bad good.1,_,done⟩
  have room' : 256 ≤ w 2 := call.sp.symm ▸ room call.valid
  have stack' : Mapped domain 256 (base w) := by
    change Mapped domain 256 (w 2-256)
    rw [call.sp]
    exact stack call.valid
  have ctx := context h call hit room' stack'
  rcases start ctx call (source call.valid) hit with ⟨bad,failed⟩ | ⟨ok,nz,p,r,pkt,loop,ready⟩
  · refine .inl ⟨?_,failed.finish ctx call link⟩
    rintro ⟨_,work,dst,size⟩
    exact (bad.resolve_left work).resolve_left dst size
  exact .inr ⟨w,a,p,_,r,ctx,call,ok,nz,pkt,loop,ready⟩

theorem blocks.bound {n : Nat} (cap : Capacity n) : 0 < blocks n ∧ blocks n ≤ 4000000 := by
  have := cap.2
  unfold blocks
  omega

private theorem away (m : RAM) (n ptr x len p : Nat) (sep : p+len ≤ ptr ∨ ptr+n ≤ p) :
    readLE (storeLE m n ptr x) len p = readLE m len p :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem halves (m : RAM) (ptr : Nat) :
    readLE m 8 ptr = readLE m 4 ptr + readLE m 4 (ptr+4)*2^32 := by
  simp only [readLE,Nat.add_assoc,Nat.reduceAdd]
  omega

theorem initial.words (ctx : Context domain mode v w) (z : RAM) :
    let b := initial v w z
    readLE b 8 (base w+96) = v 10 ∧ readLE b 8 (base w+104) = 0 ∧
    readLE b 4 (base w+112) = 0 ∧ readLE b 4 (base w+116) = 0 ∧
    readLE b 4 (base w+120) = 1 ∧ readLE b 4 (base w+124) = 4 ∧
    readLE b 4 (base w+128) = 8 ∧ readLE b 4 (base w+132) = 0 := by
  intro b
  have pair : readLE b 8 (base w+120) = 2^34+1 := by
    unfold b initial history
    iterate 5 rw [away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  have last : readLE b 8 (base w+128) = 8 := by
    unfold b initial history
    iterate 4 rw [away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  rw [halves, show base w+120+4 = base w+124 from rfl] at pair
  rw [halves, show base w+128+4 = base w+132 from rfl] at last
  have := read_fits b 4 (base w+120)
  refine ⟨?_,?_,?_,?_,by omega,by omega,by omega,by omega⟩
  · unfold b initial
    iterate 3 rw [away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (ctx.outer.fits 10)
  · unfold b initial
    iterate 2 rw [away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · unfold b initial
    rw [away _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  exact read_store _ _ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
