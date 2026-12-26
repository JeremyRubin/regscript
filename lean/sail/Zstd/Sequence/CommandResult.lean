import Zstd.Sequence.Advanced
import Zstd.Sequence.Finish

/-! First command execution from the guarded copy to the next sequence
    or the public return. The emitter may use either memset or memcpy. -/
namespace RegScript.RV64.SailProof

noncomputable section

variable {domain : Nat → Prop} {s : Cpu}

namespace ZstdOp

open Verifier
open WordEncoding (Byte)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {v : Registers} {m : RAM} {q : SequenceStart} {cmd : CommandView}
  {f : RunForm} {n tag pc : Nat} {data tail : List Byte}

theorem DirectCopy.execute (res : DirectCopy domain v m n q cmd s)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (endPtr : v 13+v 14 < 2^64)
    (apart : tag = 0 → v 13+v 14 ≤ literalSource v f ∨ literalSource v f+n ≤ v 13) :
    Link.ThroughMemory text domain (DirectAdvanced domain v m n q cmd f tag data) s := by
  have bound : cmd.literals ≤ n ∧ n ≤ v 14 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,valid,_⟩ := res
    exact ⟨valid.literal,valid.fit⟩
  apply (res.literals h plain fits payload endPtr (fun raw => by have := apart raw; omega)).bind
  intro back ready
  exact ready.copy.map fun _ copied => copied.advance h.toDirectEntry h.outputAbove

def CommandReturn (domain : Nat → Prop) (v : Registers) (pc n : Nat) (data : List Byte)
    (tag : Nat) (cmd : CommandView) (s : Cpu) : Prop :=
  ∃ k r z, Preserved v r ∧ r 10 = (if cmd.left = 0 ∧ n+cmd.length = v 14 then 1 else 0) ∧
    OutputCommand v z data tag cmd ∧
    (cmd.left = 0 → ∀ i, i < n-cmd.literals →
      ∃ x, data[if tag = 0 then cmd.literals + i else 0]? = some x ∧
        (z (v 13+cmd.size + i)).toNat = x.toNat) ∧
    Link.AtPC text domain s k pc r z

theorem DirectAdvanced.finishEmpty (res : DirectAdvanced domain v m n q cmd f tag data s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 13)
    (last : q.count = 1) (complete : cmd.literals = n) :
    CommandReturn domain v pc n data tag cmd s := by
  obtain ⟨w,u,t,a,r,z,k,b,ctx,region,_,_,_,_,regs,slots,bytes,hit⟩ := res
  rw [if_pos (by omega)] at hit
  have empty := slots.remaining
  rw [complete,Nat.sub_self] at empty
  obtain ⟨steps,j,out,held,status,same,done⟩ :=
    ctx.finishCommand h link region regs.toFixed slots.saved regs.frame regs.out
      (left := cmd.left) regs.bits empty slots.position hit
  rw [CommandView.size,complete] at status
  refine ⟨steps,j,out,held,status,?_,fun _ i hi => by omega,done⟩
  intro i hi
  obtain ⟨x,get,val⟩ := bytes i hi
  exact ⟨x,get,by rw [same _ (by omega)]; exact val⟩

end ZstdOp

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
