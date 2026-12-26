import Zstd.Sequence.Finish
import Link.Memory

/-! The terminal literal run starts at the current output position.
The repeat form needs a single source byte for the entire suffix. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

structure Trailing (domain : Nat → Prop) (v u : Registers) (z : RAM)
    (pos n src tag : Nat) : Prop where
  base : readLE z 8 (u 13) = v 13
  position : readLE z 4 (u 13+8) = pos
  tape : readLE z 8 (u 13+16) = 0
  ptr : readLE z 8 (Block.sp u+96) = src
  kind : readLE z 4 (Block.sp u+104) = tag
  count : readLE z 4 (Block.sp u+108) = n
  positive : 0 < n
  plain : tag ≤ 1
  size : pos+n ≤ v 14
  source : v 2 ≤ src
  bytes : Mapped domain (if tag = 0 then n else 1) src
  bound : tag = 0 → src+n < 2^64
  above : v 2 ≤ v 13
  room : v 13+pos+n ≤ 2^64
  dest : Mapped domain n (v 13+pos)
  apart : tag = 0 → src+n ≤ v 13+pos ∨ v 13+pos+n ≤ src

def TrailingResult (domain : Nat → Prop) (v : Registers) (z : RAM)
    (pc left pos n src tag : Nat) (s : Cpu) : Prop :=
  ∃ k r out, Preserved v r ∧ r 10 = (if left = 0 ∧ pos+n = v 14 then 1 else 0) ∧
    (∀ i, v 2 ≤ i → (i < v 13+pos ∨ v 13+pos+n ≤ i ∨ left ≠ 0) → out i = z i) ∧
    (left = 0 → ∀ i, i < n → out (v 13+pos + i) = z (src + if tag = 0 then i else 0)) ∧
    Link.AtPC text domain s k pc r out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
