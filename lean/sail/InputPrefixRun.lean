import InputPrefixGate
import InputPrefixProgram

/-! Arrive at the first stack adjustment with the authentication callback
  address, the transmitted program size and the priced stream. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {r w t : Registers} {start fuel len stream wire bytes callback : Nat}

private theorem live (same : Scratch (gateRegs r callback) w) (bound : r 14 ≤ 4000000)
    (size : w 17 = 1 + itemSize len) : PrefixRegs r (wireRegs rv w) len callback := by
  have keep (i : Nat) (ok : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 17) : w i = gateRegs r callback i :=
    same i ok.1 ok.2.1 ok.2.2
  have width : w 14 = r 14 := keep 14 (by decide)
  refine ⟨?_, keep 10 (by decide), keep 11 (by decide), keep 12 (by decide),
    keep 13 (by decide), keep 15 (by decide), keep 16 (by decide), ?_, size, keep 28 (by decide)⟩
  · intro i quiet
    have free : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 17 ∧ i ≠ 14 ∧ i ≠ 28 := by
      simp [volatile] at quiet
      omega
    simp only [wireRegs, put, free, ↓reduceIte]
    rw [keep i ⟨free.1, free.2.1, free.2.2.1⟩]
    simp only [gateRegs, countRegs, resetRegs, put, free, ↓reduceIte]
  change rv.plus (w 14) 0 = r 14
  rw [width]
  exact Nat.mod_eq_of_lt (by omega)

theorem PrefixCode.run (code : PrefixCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s r (ptr start)) (ram : Covers s m domain)
    (bounds : Verifier.Inputs r) (output : r 16 ≠ 0) (pool : r 15 ≠ 0)
    (args : PrefixInput domain (Verifier.initial m r) r stream len wire bytes callback) :
    ∃ fuel w, Link.AtPC text domain s fuel (start+47) w (Verifier.initial m r) ∧
      PrefixRegs r w len callback := by
  have gate := code.gate image ready ram bounds output args
  obtain ⟨_, u, priced, same, total, cap⟩ :=
    code.price image gate args.first args.partial
  have second : WitnessItem domain (Verifier.initial m r) (u 12+16) wire bytes := by
    rw [same 12 (by decide) (by decide) (by decide)]
    exact args.program
  obtain ⟨_, t, checked, saved, sum⟩ := code.program image priced cap second args.decoded
  have kept := same.trans saved
  have pooled : t 15 ≠ 0 := by
    rw [kept 15 (by decide) (by decide) (by decide)]
    exact pool
  have fits : t 14 ≤ 4000000 := by
    rw [kept 14 (by decide) (by decide) (by decide)]
    exact args.transmitted
  exact ⟨_, _, code.substitute image checked pooled fits, live kept args.transmitted (sum.trans total)⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
