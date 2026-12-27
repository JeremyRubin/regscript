import WalkExplicitFillStep

/-! Induct over all remaining bank pairs, including malformed reads,
  zero capacity, cursor exhaustion and the memset call on success. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {base layout raw cap cursors count : Nat}

variable {dest : Nat} {ref : RAM}

theorem BankLoop.check (more : BankLoop text domain v caller pc ref site program origin addr bytes hdr left)
    (code : DirectoryCode text site addr bytes) (test : BankTest (loadLinked text 0) site)
    (placement : BankPlacement (loadLinked text 0) site)
    (hit : Link.AtPC text domain s fuel (site-243) w m)
    (ctx : BankContext domain v w caller pc ref m program origin hdr)
    (path : BankPath program hdr banks (left+1) used xs)
    (regs : BankRegs v w banks.length (left+1))
    (tape : BankTape domain v m program origin addr bytes hdr.routines (bankIDs banks) used ys)
    (built : BankBuild v m banks hdr.banks)
    (pair : bankWords xs = some (raw,cap,ys))
    (stored : readLE m 4 (v 2+10560) = raw) (loaded : readLE m 4 (v 2+18392) = cap) :
    BankGoal text domain v caller pc ref site program origin addr bytes s := by
  obtain ⟨_, step, same⟩ := test.nonempty code.field.image ctx.bounds ctx.args.sp hit loaded
  split at step
  · rename_i zero
    apply ctx.reject code step (.ofRestores same) (fun _ _ _ _ _ _ => rfl)
    apply path.invalid
    intro b c tail read allowed _
    rw [pair] at read
    cases read
    exact allowed.1 zero
  rename_i positive
  obtain ⟨_, next, keep, live, size, request⟩ :=
    test.space code.field.image (ctx.args.restored same step) ctx.bounds step
      (regs.after same) stored tape.data.cursors tape.limit
  have stable := (BankSaved.ofRestores same).trans keep
  split at next
  · rename_i full
    apply ctx.reject code next stable maskedRAM.scratch.writes
    apply path.invalid
    intro b c tail read _ fits
    rw [pair] at read
    cases read
    exact (Nat.not_lt_of_ge fits) full
  rename_i fits
  exact more.fill code test placement next ctx stable path live tape built pair positive
    (Nat.le_of_not_gt fits) size request loaded

theorem BankLoop.step (more : BankLoop text domain v caller pc ref site program origin addr bytes hdr left)
    (code : DirectoryCode text site addr bytes) (header : HeaderCode text site)
    (test : BankTest (loadLinked text 0) site) (placement : BankPlacement (loadLinked text 0) site) :
    BankLoop text domain v caller pc ref site program origin addr bytes hdr (left+1) := by
  intro s w m fuel banks used xs hit ctx path regs tape built
  obtain ⟨_, _, _, step, same, scratch, result⟩ :=
    header.bankWords ctx.bounds hit ctx.args.sp tape.input
  cases pair : bankWords xs with
  | none =>
    rw [pair] at step
    apply ctx.reject code step (.ofRestores same) scratch.writes
    apply path.invalid
    intro b c tail read _ _
    rw [pair] at read
    contradiction
  | some tuple =>
    obtain ⟨raw,cap,ys⟩ := tuple
    rw [pair] at step
    obtain ⟨stored, loaded, input⟩ := result raw cap ys pair
    exact more.check code test placement step (ctx.step step (.ofRestores same) scratch.writes)
      path (regs.after same) (tape.read ctx.bounds scratch input) (built.scratch scratch)
      pair stored loaded

theorem BankLoop.run (code : DirectoryCode text site addr bytes) (header : HeaderCode text site)
    (test : BankTest (loadLinked text 0) site) (placement : BankPlacement (loadLinked text 0) site)
    (endCode : BankEnd (loadLinked text 0) site) (left : Nat) :
    BankLoop text domain v caller pc ref site program origin addr bytes hdr left := by
  induction left with
  | zero => exact finish endCode code
  | succ _ ih => exact ih.step code header test placement

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
