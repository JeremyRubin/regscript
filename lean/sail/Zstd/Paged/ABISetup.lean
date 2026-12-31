import Zstd.Paged.ABIState

/-! Every compressed call takes a subspan of the public input. Its
    stack, frame, output descriptor and work tables all lie outside
    that span. The complete caller allocation supplies the ROM and
    memory bounds used by the nested entropy and copy proofs. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier Decode
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix} {frame work : Nat} {o : Output}
  {prior : Zstd.SeqState} {tree : Option Zstd.Huffman}
variable {c : Zstd.Cursor} {out : Zstd.Bytes} {count x : Nat}

theorem Storage.setup (store : Storage domain mode v m)
    (ctx : Context domain mode v w) (source : Input domain mode v m body)
    (nz : v 11 ≠ 0) (pkt : Packet body (v 14) p)
    (space : Space domain v w (output mode v w p) (dataPtr v p) (pack p.payload))
    (act : Active (output mode v w p) (dataPtr v p) (pack p.payload)
      (Entropy domain (base w+96) (v 10)) (seedBytes v m) z c out)
    (ok : Accepted x ((pack p.payload).size-c.offset) count (Decode.limit (v 14) out.size))
    (coded : kind x = 2)
    (nest : Nested w u (dataPtr v p+c.offset) ((pack p.payload).size-c.offset) count x
      (Decode.limit (v 14) out.size))
    (hit : Link.AtPC text domain s fuel ZstdPC.block u z) :
    Compressed domain u z (v 10) ∧
    Area domain (output mode v w p) (Block.sp u) (u 10) (v 10) (u 11) (u 11+u 12) ∧
    dataAddress+rodata.length ≤ Block.sp u-320 := by
  have := ctx.bounds
  have := ctx.top
  have := store.above
  have := store.limit
  have := store.input
  have := ctx.args.sp
  have := store.room
  have := space.above
  have := pkt.length
  have := source.len
  have := ok.1.size
  have := ok.1.2.1
  have bytes := ok.1.bytes
  have endPtr := space.inputSpan.fits
  have cap := nest.block coded
  have tag : payload x = size x := if_neg (by rw [coded]; decide)
  have ptr : u 2 = mode.stack v-256 :=
    nest.sp.trans (congrArg (fun n => n-256) ctx.args.sp)
  have stack : Block.sp u = mode.stack v-256-848 := congrArg (fun n => n-848) ptr
  have := nest.state
  have := nest.sp
  have offset : v 11 ≤ dataPtr v p := by unfold dataPtr; omega
  have stop : dataPtr v p + (pack p.payload).size = v 11+v 12 := by
    rw [dataPtr,pack.size]; omega
  have region : Mapped domain (u 12) (u 11) :=
    fun i lo hi => space.inputSpan.mapped i (by omega) (by omega)
  have mapped : Mapped domain 848 (Block.sp u) :=
    fun i lo hi => store.stack i (by omega) (by omega)
  have input : Block.Input domain u :=
    ⟨⟨nest.toFixed.fits ctx hit,by omega,mapped⟩,by omega,region,.inl (by omega)⟩
  have block : Compressed domain u z (v 10) := by
    refine ⟨input,by omega,?_,by omega,?_,?_,by omega,store.work,by omega,by omega,by omega,
      by omega,?_⟩
    · exact fun i lo hi => store.stack i (by omega) (by omega)
    · exact fun i lo hi => ctx.stack i (by omega) (by omega)
    · rw [nest.state]
      exact act.entropy.base
    rw [cap.2.2.2,Decode.limit]; omega
  have := space.apart
  have := space.tape
  have := space.buffer
  have := space.ptr
  refine ⟨block,?_,by have := store.below; omega⟩
  refine ⟨space.layout,space.paged,space.visit,by omega,?_,mapped,by omega,by omega,
    by omega,by omega,by omega,by omega,?_,store.top,by omega,?_,by omega,store.dest,?_,?_⟩
  · exact fun i lo hi => store.stack i (by omega) (by omega)
  · exact fun live => by have := space.last live; omega
  · rw [Nat.add_sub_cancel_left]
    exact region
  · cases mode
    · simp [output]
    intro _
    have := source.apart nz rfl
    change _ ≤ v 15 ∨ v 15+2*pages (v 14) ≤ _
    omega
  cases mode
  · simp [output]
  exact fun _ => store.last rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
