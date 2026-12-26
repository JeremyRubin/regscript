import Zstd.Paged.ABIStable

/-! The common prefix pass writes the local cursor and tape pointer.
    All linked read-only data survive this pass and the public
    planner's initialization of the last-use array. -/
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

theorem parsed_below (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body) (nz : v 11 ≠ 0)
    {i : Nat} (below : i < base w) : Decode.parsed v w a body i = m i := by
  have := ctx.bounds
  have := ctx.top
  have := source.above nz
  have ptr : readLE (Decode.setup v w a) 8 (base w+136) = v 11 := by
    unfold Decode.setup
    exact (read_same _ _ fun i l r => store_outside _ 8 (base w+144) (v 12) i
      (by omega)).trans (read_store _ _ _ _ (ctx.outer.fits 11))
  have len : readLE (Decode.setup v w a) 8 (base w+136+8) = body.length :=
    (read_store _ _ _ _ (ctx.outer.fits 12)).trans source.len
  have bytes : ∀ i b, body[i]? = some b → (Decode.setup v w a (v 11 + i)).toNat = b.toNat := by
    intro i b mem
    have := (List.getElem?_eq_some_iff.mp mem).choose
    rw [Decode.setup.above ctx (by omega),call.outside _ (.inr (by omega))
      (fun plan => by have := source.apart nz plan; omega),source.bytes nz i b mem]
  have keep := (RVPrefix.memory body (base w+136) (w 13+16) (v 11)
    source.endPtr (by omega) (by omega) (by omega) ptr len bytes).2
  unfold Decode.parsed
  rw [keep i (by omega) (by omega),Decode.setup,store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans ?_ (call.outside _ (.inl (by omega))
    (fun plan => by have := (call.table plan).above; omega))
  apply Spill.untouched_byte
  intro x _
  omega


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
