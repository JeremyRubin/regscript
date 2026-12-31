import Zstd.Paged.LiteralLoopEntry
import Zstd.Paged.Resume

/-! The back edge subtracts a positive page fragment. A decoding
    failure goes straight to the common pop, without advancing output. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


def Spills (w : Registers) (m a : RAM) :=
  ∀ i, Emit.sp w+8 ≤ i → i < w 2 → a i = Emit.saved w m i

theorem countdown (hit : Resume domain s (ZstdPC.emit+39) t a)
    (r : Regs w t left) (size : t 20 = n) (bounded : left < 2^31) (fits : n ≤ left) :
    ∃ k u, Regs w u (left-n) ∧ Link.AtPC text domain s k
      (if left-n = 0 then ZstdPC.emit+376 else ZstdPC.emit+41) u a := by
  have sub : rv.subWord left n = left-n := by
    change subw left n = _
    unfold subw sx
    split <;> omega
  have done : ∃ k, Link.AtPC text domain s k
      (if left-n = 0 then ZstdPC.emit+376 else ZstdPC.emit+41) (put t 8 (left-n)) a := by
    apply hit.then_segment (k := 2) (by decide)
    rw [zstd_paged_literal_loop.count,r.count,size,sub]
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  obtain ⟨k,path⟩ := done
  exact ⟨k,put t 8 (left-n),r.update (fun _ _ ne _ _ => if_neg ne) rfl,path⟩

theorem leave {ok : Bool}
    (hit : Link.AtPC text domain s fuel (if ok then ZstdPC.emit+376 else ZstdPC.emit+347) t a)
    (stack : Emit.CallStack domain w) (link : w 1 = address pc)
    (r : Regs w t left) (spills : Spills w m a) :
    ∃ k v, Preserved w v ∧ v 10 = ok.toNat ∧ Link.AtPC text domain s k pc v a := by
  have codePath : runSegment code rv 2 (if ok then ZstdPC.emit+376 else ZstdPC.emit+347) t =
      .tail (address (ZstdPC.emit+360)) (put t 20 ok.toNat) := by
    cases ok
    · exact zstd_paged_literal_loop.fail rv t
    exact zstd_paged_literal_loop.done rv t
  have keep := r.update (u := put t 20 ok.toNat) (fun _ _ _ ne _ => if_neg ne) r.count
  exact ⟨_,Emit.codedReturn (hit.then_tail verifier_image (by decide) codePath)
    stack link keep.toProtected spills⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
