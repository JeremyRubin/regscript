import InputServiceFields
import InputStreamSetup
import InputSetupRun
import InputSetupLinked
import InputDebitRun

/-! A funded program reaches the deque with the original stream and
  callback table, a zero cursor and the default named curve. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier Verifier.Pooled WalkBatch.Preflight

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {w r v : Registers}
  {base p wire env slot stream slots width : Nat} {ticks : UInt32}
  {program xs : List UInt8}

theorem PooledFrame.streamEntry {q : Nat}
    (h : PooledFrame domain base r m)
    (ready : Ready s w (ptr (inputBase+140))) (ram : Covers s m domain)
    (fixed : Fixed base (args r) w)
    (accepted : w 10 ≠ 0) (arg : w 8 = wire)
    (item : readLE m 8 (base+32) = slot) (size : readLE m 8 (base+24) = program.length)
    (context : readLE m 8 (base+8) = env) (programPtr : readLE m 8 (base+432) = wire)
    (workspace : readLE m 8 (base+48) = p)
    (input : StreamSource domain base m slot stream xs)
    (pool : readLE m 8 (base+40) = q) (nonnull : q ≠ 0)
    (mapped : Mapped domain 4 q) (safe : q+4 ≤ base+80 ∨ base+432 ≤ q)
    (balance : readLE m 4 q = ticks.toNat)
    (layout : Layout domain base env p wire slots width program dataAddress rodata m) :
    Link.ThroughFills text domain (fun back =>
      if Compute.entry program.length ≤ ticks.toNat then
        ∃ t a, SetupWrites base a m ∧
          Funded domain back r t a base p wire slots width xs.length 37 program ticks ∧
          StreamView domain (dequeView t) a stream xs.length 0 xs ∧
          ServiceFields domain (dequeView t) a env
      else Rejected domain back r) s := by
  have := input.apart
  have setup := input_setup.run verifier_image ready ram h.input fixed accepted
    arg item size context programPtr workspace input.first.mapped input.first.room (by omega)
    input.first.data input.first.length pool nonnull mapped safe balance
  apply setup.map
  rintro back ⟨t, a, hit, held, loaded, same, fields, eq⟩
  have frame := h.keep (fun k _ _ away => same k away) (h.retain fun k away => same k (by omega))
  have fits : env < 2^64 := context ▸ read_fits m 8 _
  have table : readLE a 8 (base+88) = env := by
    rw [eq]
    simp (disch := omega) only [setupRAM, Verifier.read_disjoint, read_store]
  have step := frame.charge hit held loaded fields table (layout.keep same.frame)
  split
  · rename_i enough
    rw [if_pos enough] at step
    have machine := step.input.machine.trans step.machine
    exact ⟨_, _, debitRAM.keep.trans same, step, input.debit eq machine step.counters,
      debitRAM.services h.input eq fits machine⟩
  rename_i short
  rwa [if_neg short] at step

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
