import RegScript.RV.Emit.Start
import RegScript.RV.Copy.Host

namespace RegScript.RVEmitLiterals
open RV64 FourHNative
open RVCopyLiterals (Host fill)

set_option maxRecDepth 16384

/-- Dispatch through the link supplied by the actual call. The host
may clobber every caller-saved register, including the link itself. -/
def resume (host : Host) (fuel : Nat) (a : Registers) (m : RAM) :=
  (dispatch code.length (jalrTarget (a 1) 0) (host a m) (execute rv code fuel)).drive m

/-- Resolve at most one memory call, checking the spans and the
non-overlap required by memcpy. Other targets remain observable. -/
def serve (host : Host) (fuel : Nat) : Trace × RAM → Trace × RAM
  | (.tail target a, m) =>
    if target = 0x12000 then
      if a 10+a 12 ≤ 2^64 ∧ a 11+a 12 ≤ 2^64 ∧
          (a 10+a 12 ≤ a 11 ∨ a 11+a 12 ≤ a 10) then
        resume host fuel a (copyBytes m (a 11) (a 10) (a 12))
      else (.fault, m)
    else if target = 0x12004 then
      if a 10+a 12 ≤ 2^64 then
        resume host fuel a (fun p =>
          if a 10 ≤ p ∧ p < a 10+a 12 then (a 11).toUInt8 else m p)
      else (.fault, m)
    else (.tail target a, m)
  | run => run

variable {host : Host} {a r : Registers} {pc src dst n : Nat}

theorem resume_at (fuel : Nat) (m : RAM) (link : a 1 = address pc) (inside : pc < 378) :
    resume host fuel a m = (execute rv code fuel pc (host a m)).drive m := by
  have bound : address pc < 2^64 := by unfold address origin; omega
  have aligned : address pc % 4 = 0 := by unfold address origin; omega
  have hit : origin ≤ address pc ∧ address pc < address code.length := by
    rw [code_length]
    unfold address
    omega
  rw [resume, link, target_aligned bound aligned, dispatch, if_neg (fun h => h aligned),
    if_pos hit, show (address pc - origin) / 4 = pc by unfold address; omega]

theorem serve_done {run : Trace × RAM} (fuel : Nat)
    (valid : host.Valid (r 1)) (done : Returned r 1 run.1) :
    serve host fuel run = run := by
  obtain ⟨t, m⟩ := run
  cases t <;> try contradiction
  obtain ⟨rfl, _⟩ := done
  rw [serve, if_neg valid.copy, if_neg valid.set]

theorem serve_copy (fuel : Nat) (m : RAM) (link : a 1 = address pc) (inside : pc < 378)
    (toPtr : a 10 = dst) (fromPtr : a 11 = src) (count : a 12 = n)
    (out : dst+n ≤ 2^64) (input : src+n < 2^64) (apart : dst+n ≤ src ∨ src+n ≤ dst) :
    let after := copyBytes m src dst n
    serve host fuel (.tail 0x12000 a, m) = (execute rv code fuel pc (host a after)).drive after := by
  dsimp only
  rw [serve, if_pos rfl, toPtr, fromPtr, count, if_pos ⟨out, Nat.le_of_lt input, apart⟩,
    resume_at fuel _ link inside]

theorem serve_fill (fuel : Nat) (m : RAM) (link : a 1 = address pc) (inside : pc < 378)
    (toPtr : a 10 = dst) (byte : a 11 = (m src).toNat) (count : a 12 = n)
    (out : dst+n ≤ 2^64) :
    let after := fill m src dst n
    serve host fuel (.tail 0x12004 a, m) = (execute rv code fuel pc (host a after)).drive after := by
  dsimp only
  rw [serve, if_neg (by decide), if_pos rfl, toPtr, byte, count, if_pos out,
    show (m src).toNat.toUInt8 = m src by simp, resume_at fuel _ link inside]
  rfl

end RegScript.RVEmitLiterals
