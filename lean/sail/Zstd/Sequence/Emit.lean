import ZstdEmitRun
import Link.Memory

/-! Uniform memory semantics for the nonempty suffix. The inline
    raw byte, imported memcpy and imported memset all resume at the
    caller's actual link, with the literal count exhausted. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def emitRAM (w : Registers) (m : RAM) (base src kind pos : Nat) :=
  let a := advancedAt w m pos
  drained w (if kind = 0 then shifted w src (Link.moveBytes a (base+pos) src (w 13))
    else Link.fillBytes a (base+pos) (m src).toNat (w 13))

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel base src kind pos pc : Nat}

private theorem inlineMove (h : Resident domain w m base src 0 pos)
    (one : w 13 = 1) (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src) :
    let a := advancedAt w m pos
    storeLE a 1 (base+pos) (m src).toNat = Link.moveBytes a (base+pos) src (w 13) := by
  dsimp only
  funext i
  by_cases eq : i = base+pos
  · subst i
    rw [Link.moveBytes, if_pos (by omega), Nat.sub_self,
      show src+0 = src from rfl]
    have keep : advancedAt w m pos src = m src :=
      (store_outside _ _ _ _ _ away).trans (h.keep src source)
    rw [keep]
    simp [storeLE]
  rw [store_outside _ _ _ _ _ (by omega), Link.moveBytes, if_neg (by omega)]

theorem zstdEmit (hit : Link.AtPC text domain s fuel 8319 w m)
    (h : Resident domain w m base src kind pos) (link : w 1 = address pc)
    (mapped : Mapped domain (if kind = 0 then w 13 else 1) src)
    (source : w 2 ≤ src) (away : src < w 11+8 ∨ w 11+12 ≤ src)
    (bound : kind = 0 → src+w 13 < 2^64) (output : Destination domain w (base+pos))
    (apart : kind = 0 → src+w 13 ≤ base+pos ∨ base+pos+w 13 ≤ src) :
    Link.ThroughMemory text domain (fun back => ∃ k t, Preserved w t ∧ t 10 = 1 ∧
      Link.AtPC text domain back k pc t (emitRAM w m base src kind pos)) s := by
  by_cases raw : kind = 0
  · subst kind
    rw [if_pos rfl] at mapped
    by_cases one : w 13 = 1
    · rw [one] at mapped
      obtain ⟨t,keep,ok,done⟩ := zstdEmitInlineAt hit h link one mapped source away (bound rfl) output
      rw [inlineMove h one source away] at done
      exact .done ⟨fuel+57,t,keep,ok,done⟩
    obtain ⟨r,call,abi,dst,data,len,disjoint,_,resume⟩ :=
      zstdEmitRaw hit h link one mapped (bound rfl) output (apart rfl)
    apply Link.ThroughMemory.copy call ⟨abi,disjoint.symm⟩
    intro back t ready ram same
    rw [dst,data,len] at ram
    exact .done ⟨22,resume back t ready ram same⟩
  have : kind = 1 := by have := h.plain; omega
  subst kind
  rw [if_neg (by decide)] at mapped
  exact (zstdEmitRle hit h link mapped source away output).memory.map fun _ done => ⟨20,done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
