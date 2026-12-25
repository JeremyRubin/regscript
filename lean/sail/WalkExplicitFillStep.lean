import WalkExplicitQuotaStep

/-! Resume after the external fill with arbitrary volatile registers.
  The saved request and masked code suffice for the width check. -/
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

theorem BankLoop.fill (more : BankLoop text domain v caller pc ref site program origin addr bytes hdr left)
    (code : DirectoryCode text site addr bytes) (test : BankTest (loadLinked text 0) site)
    (placement : BankPlacement (loadLinked text 0) site)
    (hit : Link.AtPC text domain s fuel (site-230) t (maskedRAM v m raw))
    (ctx : BankContext domain v w caller pc ref m program origin hdr) (keep : BankSaved w t)
    (path : BankPath program hdr banks (left+1) used xs)
    (regs : BankRegs v t banks.length (left+1))
    (tape : BankTape domain v m program origin addr bytes hdr.routines (bankIDs banks) used ys)
    (built : BankBuild v m banks hdr.banks)
    (pair : bankWords xs = some (raw,cap,ys)) (positive : cap ≠ 0)
    (fits : (bankIDs banks).length+raw/4096 ≤ 255)
    (size : t 10 = (bankIDs banks).length) (request : t 19 = raw/4096)
    (loaded : readLE m 4 (v 2+18392) = cap) :
    BankGoal text domain v caller pc ref site program origin addr bytes s := by
  have small := ctx.banks
  have count := path.count
  have idx : banks.length < 64 := by omega
  apply test.fill code.field.image ctx.bounds hit regs idx size request fits
  intro back u ready mem same value
  have saved := keep.trans (.ofRestores same)
  have ptr := (saved 20 rfl (by decide)).trans ctx.args.baseAddress
  obtain ⟨amount, masked, _⟩ :=
    filledRAM.fields (i := banks.length) fits tape.data.cursors loaded
  obtain ⟨_, step, stable, live, format⟩ := placement.checkFormat code.field.image ctx.bounds
    ready mem ptr (regs.after same) amount masked value fits (by omega)
  have kept := saved.trans stable
  split at step
  · rename_i ok
    exact more.quota code placement step (ctx.step step kept (boundRAM.writes fits)) path live
      tape built pair positive fits format ok loaded
  rename_i invalid
  apply ctx.reject code step kept (boundRAM.writes fits)
  apply path.invalid
  intro b c tail read allowed _
  rw [pair] at read
  cases read
  exact invalid allowed.2.1

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
