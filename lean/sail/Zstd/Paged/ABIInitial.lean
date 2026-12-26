import Zstd.Paged.ABIPrefix

/-! The first compressed call begins with empty entropy tables and
    the standard three recent offsets already stored in the frame. -/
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

private theorem low {n k ptr : Nat} (zero : readLE z n ptr = 0) (small : k ≤ n) :
    readLE z k ptr = 0 := by
  induction k generalizing ptr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [readLE] at zero ⊢
      rw [ih (n := n) (by omega) (by omega)]
      omega

theorem Storage.initial (store : Storage domain mode v m) (ctx : Context domain mode v w)
    (call : Call domain mode v m w a) (source : Input domain mode v m body) (nz : v 11 ≠ 0) :
    Entropy domain (base w+96) (v 10) (Decode.startRAM v w a body) none Zstd.initialSeq := by
  have := ctx.top
  have := ctx.bounds
  have := store.below
  have := store.room
  have sp : base w = mode.stack v-256 := congrArg (fun n => n-256) ctx.args.sp
  obtain ⟨ptr,zero,_,_,first,second,third,off⟩ := Decode.initial.words ctx (Decode.parsed v w a body)
  refine ⟨ptr,⟨store.rom.mapped,?_⟩,?_,?_,Zstd.initial_valid,by decide,?_⟩
  · intro i hi
    unfold Decode.startRAM
    rw [Decode.initial.keep (.inl (by omega)),parsed_below ctx call source nz (by omega)]
    exact store.rom.bytes i hi
  · intro u eq
    rw [Coded.Previous,eq]
    exact low (k := 4) zero (by decide)
  · intro u eq
    rw [Tables.Prior,eq]
    exact low (k := 1) off (by decide)
  exact ⟨by omega,fun i lo hi => ctx.stack i (by omega) (by omega),
    first,second,third,by decide,by decide,by decide⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
