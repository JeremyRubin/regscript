import Zstd.Resident.GuardChecks
import Zstd.Build.Direct
import ZstdInvoke

/-! Resident ABI rejections that do not read any caller-owned input
    bytes or require the output or workspace to be mapped. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open RVPrefix

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m : RAM} {v w : Registers} {pc : Nat}

/-- Only the pointer field of the input record is read for a null
    input. In particular, the length register is unconstrained. -/
private theorem nullInput (h : DirectEntry domain v) (link : v 1 = address pc)
    (args : Arguments v w ZstdPC.raw) (hit : Link.AtPC text domain s 8 ZstdPC.decode w (direct v m))
    (null : v 11 = 0) : DirectFailure domain v pc s := by
  have := h.top
  have := h.innerTop
  have := h.fits 2
  have := h.small
  obtain ⟨t, regs, ret, p, out, cpu, steps, entry, ram⟩ :=
    zstd_decode.prefixCall verifier_image h args hit
  have source : readLE (setup v w m) 8 (inner v+136) = 0 := by
    unfold setup
    dsimp only
    rw [read_same (other := storeLE (applyStores (Spill.saves w (inner v) decodeSlots)
      (direct v m)) 8 (inner v+136) (v 11)) _ _
      (fun i lo hi => store_outside _ _ _ _ _ (by omega))]
    exact (read_store _ _ _ _ (h.fits 11)).trans null
  have run := call_read_prefix t [] (ptr := inner v+136) (tape := stack v+24)
    (base := 0) (by omega) (by omega) (by decide)
  rw [call, put_same p, put_same out, events, if_pos rfl, if_pos rfl] at run
  have reads : ∀ n a b, Event.read n a b ∈ [Event.read 8 (inner v+136) 0] →
      Mapped domain n a := by
    intro n a b mem
    simp only [List.mem_singleton, Event.read.injEq] at mem
    obtain ⟨rfl,rfl,rfl⟩ := mem
    exact fun i lo hi => h.localStack i (by omega) (by omega)
  obtain ⟨u, same, result, cpu', more, final⟩ :=
    zstd_prefix.invoke entry ram ret run ⟨source, trivial⟩ reads
  have reached : Link.AtPC text domain s (8+28+81) (ZstdPC.decode+28) u (setup v w m) :=
    ⟨cpu', steps.append more, final⟩
  have frame : ReturnFrame v w m (setup v w m) := ⟨args.fits h hit, fun _ _ => rfl⟩
  have tested : Link.AtPC text domain s (8+28+81+2) (ZstdPC.decode+126)
      (put u 11 (v 14)) (setup v w m) := by
    apply reached.then_segment verifier_image (k := 2) (by decide)
    change Link.Reaches domain (runSegment code rv 2 (ZstdPC.decode+28) u) (setup v w m) _
    rw [zstd_decode.compare, (regs.keep same).out,
      show rv.plus (stack v+8) 12 = stack v+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.mapped i (by omega) (by omega)) (frame.size h) ?_
    dsimp only
    rw [show rv.signed 32 (v 14) = v 14 from if_pos (by omega), result, if_pos (Ne.symm h.size)]
    exact Link.Reaches.tail _ _ _ _
  have reject := tested.then_tail verifier_image (by decide) (zstd_decode.reject _ _)
  have liveRegs := (regs.keep same).keep (Preserved.put_reg _ 11 (v 14) rfl)
  obtain ⟨r, hold, zero, back⟩ := zstd_decode.unwind zstd_entry verifier_image h link args
    (liveRegs.keep (Preserved.put_reg _ 10 _ rfl)) frame reject
  exact ⟨_, r, _, hold, zero, back⟩

theorem zstdResidentGuard (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : Entry domain v)
    (room : 256 ≤ stack v) (localStack : Mapped domain 256 (inner v))
    (bad : v 10 = 0 ∨ v 11 = 0 ∨ v 13 = 0 ∨ v 14 = 0 ∨ 131072 < v 14) :
    Link.ThroughFills text domain (DirectFailure domain v pc) s := by
  by_cases small : v 14 ≤ 131072
  · apply zstd_entry.invoke verifier_image entry ram h small
    intro back w args hit
    apply Link.ThroughFills.done
    by_cases early : v 10 = 0 ∨ v 13 = 0 ∨ v 14 = 0
    · obtain ⟨n, u, same, zero, done⟩ :=
        zstd_decode.earlyReject zstd_entry verifier_image h room localStack link args hit small early
      exact ⟨n, u, _, same, zero, done⟩
    exact nullInput ⟨h, room, localStack, by omega, by omega, by omega, small⟩ link args hit (by omega)
  obtain ⟨u, same, zero, done⟩ :=
    zstd_entry.oversize verifier_image entry ram h link (Nat.lt_of_not_ge small)
  exact .done ⟨20, u, _, same, zero, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
