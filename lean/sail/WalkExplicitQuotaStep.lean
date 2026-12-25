import WalkExplicitLoop

/-! A failed quota test rules out the whole parse. A successful one
  commits the new record before invoking the induction hypothesis. -/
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

theorem BankLoop.quota (more : BankLoop text domain v caller pc ref site program origin addr bytes hdr left)
    (code : DirectoryCode text site addr bytes) (placement : BankPlacement (loadLinked text 0) site)
    (hit : Link.AtPC text domain s fuel (site-215) w
      (boundRAM v m banks.length (bankIDs banks).length raw))
    (ctx : BankContext domain v w caller pc ref
      (boundRAM v m banks.length (bankIDs banks).length raw) program origin hdr)
    (path : BankPath program hdr banks (left+1) used xs)
    (regs : BankRegs v w banks.length (left+1))
    (tape : BankTape domain v m program origin addr bytes hdr.routines (bankIDs banks) used ys)
    (built : BankBuild v m banks hdr.banks)
    (pair : bankWords xs = some (raw,cap,ys)) (positive : cap ≠ 0)
    (fits : (bankIDs banks).length+raw/4096 ≤ 255)
    (format : Formatted w (raw%4096)) (ok : validWord (raw%4096))
    (loaded : readLE m 4 (v 2+18392) = cap) :
    BankGoal text domain v caller pc ref site program origin addr bytes s := by
  have image := code.field.image
  have small := ctx.banks
  have size := path.count
  have idx : banks.length < 64 := by omega
  have base : raw%4096 < 4096 := by omega
  have bound := tape.bindIDs ctx.bounds fits banks.length
  obtain ⟨_, _, capacity⟩ := filledRAM.fields (i := banks.length) fits tape.data.cursors loaded
  obtain ⟨_, step, same, priced⟩ := placement.checkQuota image ctx.bounds hit ctx.args regs
    format ok bound.offset tape.room capacity
  split at step
  · rename_i full
    apply ctx.reject code step (.ofRestores same) (fun _ _ _ _ _ _ => rfl)
    apply path.invalid
    intro b c ys read allowed _
    rw [pair] at read
    cases read
    exact (Nat.not_lt_of_ge allowed.2.2) full
  rename_i room
  have quota := Nat.le_of_not_gt room
  have args := ctx.args.restored same step
  obtain ⟨_, _, store, keep, stride, count⟩ := placement.place image args ctx.bounds
    step (regs.after same) idx base ok (priced quota) quota
  have stable := composeSaved same keep
  obtain ⟨_, next, saved, live⟩ := placement.next image (args.restored keep store) ctx.bounds
    store (regs.after stable) (by omega) stride count (placedRAM.offset idx bound.offset) quota
  have nextCtx := ctx.step next ((BankSaved.ofRestores stable).trans saved) (committedRAM.writes idx)
  have path' := path.push pair ⟨positive, ok, quota⟩
  have state := tape.advance ctx.bounds idx fits quota
  exact more next nextCtx path' (by rw [List.length_append]; exact live) state
    ((built.bound fits).append idx ⟨positive, ok, quota⟩)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
