import Zstd.Sequence.FinishTrailing
import Zstd.Sequence.Restart
import Zstd.Sequence.CommandResult

/-! Locate the remaining raw or repeated literals inside the original
    input. The last command has already advanced the output position. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

structure ResidentBuffers (v : Registers) : Prop where
  endPtr : v 13+v 14 < 2^64
  input : v 13+v 14 ≤ v 11 ∨ v 11+v 12 ≤ v 13
  work : v 13+v 14 ≤ v 10 ∨ v 10+5120 ≤ v 13

variable {domain : Nat → Prop} {s : Cpu} {v u : Registers} {m a z : RAM}
  {q : SequenceStart} {cmd : CommandView} {f : RunForm} {n tag pc : Nat}
  {data tail : List Byte}

theorem ResidentBuffers.apart (space : ResidentBuffers v)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (payload : data.length = if tag = 0 then n else 1) (raw : tag = 0) :
    v 13+v 14 ≤ literalSource v f ∨ literalSource v f+n ≤ v 13 := by
  have := space.input
  have len := h.source.length
  simp only [List.length_append,RunForm.headerLength] at len
  rw [if_pos raw] at payload
  unfold literalSource
  omega

theorem RestartSlots.trailing {used pos spill : Nat} {hist : Nat × Nat × Nat}
    (rs : RestartSlots domain v u a z q hist (literalSource v f + if tag = 0 then used else 0)
      tag (n-used) pos spill)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (payload : data.length = if tag = 0 then n else 1)
    (space : ResidentBuffers v) (more : used < n) (room : pos+(n-used) ≤ v 14) :
    Trailing domain v u z pos (n-used) (literalSource v f + if tag = 0 then used else 0) tag := by
  have := h.outputFits
  have := h.dataAbove
  have size := h.source.fits
  have bound : literalSource v f+data.length ≤ v 11+
      (sizeField (v 14) ++ (f.header tag n ++ (data ++ tail))).length := by
    simp only [List.length_append,RunForm.headerLength,literalSource]
    omega
  have start : v 11 ≤ literalSource v f := by unfold literalSource; omega
  refine ⟨rs.out.base,rs.out.position,rs.out.tape,rs.ptr,rs.kind,rs.remaining,by omega,
    plain,room,by omega,?_,?_,h.outputAbove,by omega,?_,?_⟩
  · intro i lo hi
    apply h.source.mapped i (by omega)
    split at payload <;> rename_i raw
    · simp only [if_pos raw] at hi
      omega
    simp only [if_neg raw] at hi
    omega
  · intro raw
    rw [if_pos raw] at payload ⊢
    omega
  · exact fun i lo hi => h.buffer i (by omega) (by omega)
  intro raw
  have := space.apart h payload raw
  rw [if_pos raw]
  omega

theorem TrailingResult.command
    (res : TrailingResult domain v z pc cmd.left cmd.size (n-cmd.literals)
      (literalSource v f + if tag = 0 then cmd.literals else 0) tag s)
    (above : v 2 ≤ v 13) (used : cmd.literals ≤ n)
    (payload : data.length = if tag = 0 then n else 1)
    (bytes : OutputCommand v z data tag cmd)
    (source : ∀ i b, data[i]? = some b → (z (literalSource v f + i)).toNat = b.toNat) :
    CommandReturn domain v pc n data tag cmd s := by
  obtain ⟨k,r,out,held,status,same,copy,done⟩ := res
  rw [show cmd.size+(n-cmd.literals) = n+cmd.length by unfold CommandView.size; omega] at status
  refine ⟨k,r,out,held,status,?_,?_,done⟩
  · intro i hi
    obtain ⟨x,get,val⟩ := bytes i hi
    change i < cmd.size at hi
    exact ⟨x,get,by rw [same _ (by omega) (.inl (by omega))]; exact val⟩
  intro empty i hi
  have index : (if tag = 0 then cmd.literals + i else 0) < data.length := by
    rw [payload]
    split <;> omega
  have get := List.getElem?_eq_getElem index
  refine ⟨_,get,?_⟩
  rw [copy empty i hi, Nat.add_assoc]
  have eq : (if tag = 0 then cmd.literals else 0)+(if tag = 0 then i else 0) =
      (if tag = 0 then cmd.literals + i else 0) := by split <;> rfl
  rw [eq]
  exact source _ _ get

theorem DirectAdvanced.finish (res : DirectAdvanced domain v m n q cmd f tag data s)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (link : v 1 = address pc) (work : v 2 ≤ v 10)
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (space : ResidentBuffers v) (last : q.count = 1) :
    Link.ThroughMemory text domain (CommandReturn domain v pc n data tag cmd) s := by
  by_cases complete : cmd.literals = n
  · exact .done (res.finishEmpty h.toDirectEntry link h.outputAbove last complete)
  obtain ⟨w,u,t,a,r,z,k,b,ctx,region,ok,regs,mem,span,loop,advanced,bytes,hit⟩ := res
  have rs := ctx.restartSlots h.toDirectEntry work h.dataAbove h.outputAbove space.input space.work
    region ok regs mem span advanced
  have := ok.literal
  have := ok.fit
  have := ok.matchLen
  have remain := rs.trailing h plain payload space (by omega) (by unfold CommandView.size; omega)
  rw [if_pos (by omega)] at hit
  have run := ctx.finishTrailing h.toDirectEntry link region loop.toFixed rs.saved loop.frame
    loop.out (left := cmd.left) loop.bits remain hit
  exact run.map fun _ done => done.command h.outputAbove ok.literal payload bytes
    (rs.payload ctx h plain fits)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
