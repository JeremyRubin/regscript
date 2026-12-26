import Zstd.Paged.ABIState

/-! Emitting plain literals preserves the frame and the entire
    workspace. This also covers the state inherited by a later block
    that requests a repeat Huffman or sequence table. -/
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

theorem Entropy.same (h : Entropy domain frame work m tree prior)
    (head : ∀ i, frame ≤ i → i < frame+37 → z i = m i)
    (rows : ∀ i, work ≤ i → i < work+9216 → z i = m i)
    (rom : Link.Rodata domain dataAddress rodata z) :
    Entropy domain frame work z tree prior := by
  refine ⟨(read_same _ _ fun i l r => head i l (by omega)).trans h.base,rom,?_,?_,
    h.valid,h.positive,?_⟩
  · intro u eq
    have state := h.previous u eq
    cases tree with
    | none =>
      exact (read_same _ _ fun i l r => head i (by omega) (by omega)).trans state
    | some tree =>
      exact Emit.CodeTable.same state (fun i l r => head i (by omega) (by omega))
        (fun i l r => rows i (by omega) r)
  · intro u eq
    exact (h.tables u eq).same (fun i l r => head i (by omega) (by omega))
      (fun i l r => rows i l (by omega))
  exact { h.recent with
    one := (read_same _ _ fun i l r => head i (by omega) (by omega)).trans h.recent.one
    two := (read_same _ _ fun i l r => head i (by omega) (by omega)).trans h.recent.two
    three := (read_same _ _ fun i l r => head i (by omega) (by omega)).trans h.recent.three }

theorem Storage.stable (store : Storage domain mode v m) (ctx : Context domain mode v w)
    (p : Zstd.Prefix) :
    Stable w (output mode v w p) (Entropy domain (base w+96) (v 10)) := by
  intro a z tree prior state keeps
  have := ctx.top
  have := ctx.bounds
  have := store.above
  have := store.buffer.above
  have := store.dest
  have := ctx.args.sp
  have := store.below
  have := store.room
  have ptr : w 2 = mode.stack v := ctx.args.sp
  have sp : base w = mode.stack v-256 := congrArg (fun n => n-256) ptr
  simp only [Keeps,output] at keeps
  exact state.same
    (fun i lo hi => keeps i (by omega) (by omega) (by omega) (by omega))
    (fun i lo hi => keeps i (by omega) (by omega) (by omega) (by omega))
    ⟨state.rom.mapped,fun i hi =>
      (keeps _ (by omega) (by omega) (by omega) (by omega)).trans (state.rom.bytes i hi)⟩

theorem Storage.space (store : Storage domain mode v m) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body)
    (nz : v 11 ≠ 0) (pkt : Packet body (v 14) p) :
    Space domain v w (output mode v w p) (dataPtr v p) (pack p.payload) := by
  have := store.room
  have sp : base w = mode.stack v-256 := congrArg (fun n => n-256) ctx.args.sp
  exact pkt.space ctx call source store.buffer nz store.visit (by omega)
    (fun i lo hi => store.stack i (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
