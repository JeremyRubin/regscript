import Zstd.Paged.DecodeLoop
import Zstd.Paged.DecodeCursor
import Zstd.Paged.DecodeHeaderVerifier

/-! Initialize the shared Frame and the multi-block input cursor.
    The prefix has already checked the unused bits of the tape. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def history (w : Registers) (z : RAM) :=
  storeLE (storeLE z 8 (base w+120) (2^34+1)) 8 (base w+128) 8

def initial (v w : Registers) (z : RAM) :=
  let f := storeLE (storeLE (history w z) 8 (base w+96) (v 10)) 8 (base w+104) 0
  storeLE (storeLE f 4 (base w+112) 0) 4 (base w+116) 0

def dataPtr (v : Registers) (p : Zstd.Prefix) := v 11+5+p.tape.length
def blocks (n : Nat) := n/1024+1

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix}

theorem initial.keep {i : Nat} (away : i < base w+96 ∨ base w+136 ≤ i) :
    initial v w z i = z i := by
  unfold initial history
  repeat rw [store_outside _ _ _ _ _ (by omega)]

theorem initial.loop (ctx : Context domain mode v w) (source : Input domain mode v m body)
    (pkt : Packet body (v 14) p) (nz : v 11 ≠ 0)
    (regs : ReaderRegs v w t) (matchSize : t 10 = v 14)
    (hit : Link.AtPC text domain s fuel (ZstdPC.decode+30) t (parsed v w a body)) :
    ∃ r, Loop w r (dataPtr v p) p.payload.length (blocks (v 14)) ∧
      Link.AtPC text domain s (fuel+21) (ZstdPC.decode+64) r (initial v w (parsed v w a body)) := by
  have resident : ResidentCode (loadLinked text 0) ZstdPC.decode ZstdPC.block := zstd_resident
  have code : HeaderCode (loadLinked text 0) ZstdPC.decode := zstd_paged_header
  let z := parsed v w a body
  obtain ⟨tape,data,len⟩ := pkt.cursor ctx source nz a
  have := ctx.top
  have := ctx.bounds
  have := ctx.cap.2
  let r := frameRegs rv t (v 11+5) p.payload.length
  have beginFrame : Link.AtPC text domain s (fuel+14) (ZstdPC.decode+44) r (initial v w z) := by
    apply hit.then_segment verifier_image (k := 14) (by decide)
    rw [resident.frame, regs.tape, show rv.plus (w 13+16) 0 = w 13+16 from
      Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => ctx.output i (by omega) (by omega)) tape ?_
    rw [regs.sp,ctx.add 120 (by decide),ctx.add 128 (by decide),ctx.add 144 (by decide)]
    have load : readLE (history w z) 8 (base w+144) = p.payload.length := by
      refine Eq.trans (read_same _ _ ?_) len
      intro i lo hi
      rw [history,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
    refine Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.load (fun i lo hi => ctx.stack i (by omega) (by omega)) load ?_))
    dsimp only
    rw [regs.work,ctx.add 96 (by decide),ctx.add 104 (by decide),ctx.add 112 (by decide),
      ctx.add 116 (by decide), if_neg (by omega)]
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.store rfl
      (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))))
  let u := loopRegs rv r (dataPtr v p)
  have kept : Fixed w u := by
    unfold u loopRegs r frameRegs
    repeat first | exact regs.toFixed | refine Fixed.update ?_ (by decide)
  have budget : u 22 = blocks (v 14) := by
    change addw (rv.plus (t 10) 0 >>> 10) 1 = _
    rw [matchSize, show rv.plus (v 14) 0 = v 14 from Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow,addw,Nat.mod_eq_of_lt (by omega),sx,if_pos (by omega)]
    rfl
  refine ⟨u,⟨⟨kept,regs.out,rfl,by exact (show highLimit = 2^64-131072 by decide),
    by exact (show rv.plus highLimit (2^64-8) = 2^64-131080 by decide)⟩,rfl,rfl,budget⟩,?_⟩
  apply beginFrame.then_segment verifier_image (k := 7) (by decide)
  rw [code.init, show r 2 = base w from regs.sp, ctx.add 136 (by decide)]
  have load : readLE (initial v w z) 8 (base w+136) = dataPtr v p :=
    (read_same _ _ (fun i lo hi => initial.keep (.inr lo))).trans data
  exact Link.Reaches.load (fun i lo hi => ctx.stack i (by omega) (by omega)) load
    (Link.Reaches.tail _ _ _ _)

def startRAM (v w : Registers) (a : RAM) (body : List Byte) :=
  initial v w (parsed v w a body)

theorem startRAM.keep (ctx : Context domain mode v w) (ok : Parsed v w a body)
    {i : Nat} (lo : w 2 ≤ i) (away : i < w 13+16 ∨ w 13+24 ≤ i) :
    startRAM v w a body i = a i :=
  (initial.keep (.inr (by have := ctx.top; omega))).trans (ok.keep i lo away)

theorem startRAM.frame (ctx : Context domain mode v w) (ok : Parsed v w a body) :
    Frame v w a (startRAM v w a body) := by
  have := ctx.top
  have := ctx.bounds
  exact ok.frame.keep (fun i lo hi => initial.keep (.inr (by omega)))
    (fun i lo hi => initial.keep (.inr (by omega))) ctx.room

theorem startRAM.position (ctx : Context domain mode v w)
    (ok : Parsed v w a body) (call : Call domain mode v m w a) :
    Position w (startRAM v w a body) (v 14) 0 := by
  have := ctx.bounds
  exact ⟨(read_same _ _ fun i lo hi => startRAM.keep ctx ok (by omega) (by omega)).trans
    call.fields.size,(read_same _ _ fun i lo hi => startRAM.keep ctx ok (by omega)
    (by omega)).trans call.fields.position,Nat.zero_le _⟩

theorem Packet.span (pkt : Packet body (v 14) p) (source : Input domain mode v m body)
    (nz : v 11 ≠ 0) : Span domain (dataPtr v p) p.payload.length := by
  have := source.endPtr
  have := pkt.length
  unfold dataPtr
  exact ⟨by omega, by omega, fun i lo hi => source.mapped nz i (by omega) (by omega)⟩

theorem start (ctx : Context domain mode v w) (call : Call domain mode v m w a)
    (source : Input domain mode v m body) (hit : Link.AtPC text domain s fuel ZstdPC.decode w a) :
    (v 10 = 0 ∨ v 13 = 0 ∨ prefixResult (v 11) body ≠ v 14) ∧ Back domain mode v w a 0 s ∨
    Parsed v w a body ∧ v 11 ≠ 0 ∧ ∃ p r, Packet body (v 14) p ∧
      Loop w r (dataPtr v p) p.payload.length (blocks (v 14)) ∧
      Link.AtPC text domain s (fuel+132) (ZstdPC.decode+64) r (startRAM v w a body) := by
  rcases parse ctx call source hit with reject | ⟨ok,t,regs,matchSize,ready⟩
  · exact .inl reject
  obtain ⟨nz,p,pkt⟩ := packet ctx.cap ok.result
  obtain ⟨r,loop,run⟩ := initial.loop ctx source pkt nz regs matchSize ready
  exact .inr ⟨ok,nz,p,r,pkt,loop,run⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
