import RegScript.RV.Copy.Tail
import RegScript.RV.Copy.Source

namespace RegScript.RVCopyLiterals
open RV64 FourHNative

set_option maxRecDepth 8192

abbrev Host := Registers → RAM → Registers

structure Host.Valid (host : Host) (ret : Nat) : Prop where
  copy : ret ≠ 0x12000
  set : ret ≠ 0x12004
  safe : ∀ a m, Restores a (host a m)

def resume (host : Host) (a : Registers) (k : Nat) (m : RAM) :=
  (dispatch code.length (jalrTarget (a 1) 0) (host a m) (execute rv code k)).drive m

/-- At most one external call. Use the machine arguments and the
link left by JALR. Reject overlapping memcpy spans and address wrap. -/
def serve (host : Host) (ret : Nat) : Trace × RAM → Trace × RAM
  | (.tail target a, m) =>
    if target = ret then (.tail target a, m)
    else if target = 0x12000 ∧ a 10+a 12 ≤ 2^64 ∧ a 11+a 12 ≤ 2^64 ∧
        (a 10+a 12 ≤ a 11 ∨ a 11+a 12 ≤ a 10) then
      resume host a 17 (copyBytes m (a 11) (a 10) (a 12))
    else if target = 0x12004 ∧ a 10+a 12 ≤ 2^64 then
      resume host a 15 (fun p =>
        if a 10 ≤ p ∧ p < a 10+a 12 then (a 11).toUInt8 else m p)
    else (.fault, m)
  | (_, m) => (.fault, m)

theorem serve_done {r : Registers} {run : Trace × RAM} (host : Host)
    (done : Returned r 1 run.1) : serve host (r 1) run = run := by
  obtain ⟨t, m⟩ := run
  cases t <;> try contradiction
  obtain ⟨rfl, _⟩ := done
  rw [serve, if_pos rfl]

theorem serve_copy {host : Host} {ret src dst n : Nat} {a : Registers} (m : RAM)
    (valid : host.Valid ret) (link : a 1 = address 43)
    (toPtr : a 10 = dst) (fromPtr : a 11 = src) (count : a 12 = n)
    (out : dst+n ≤ 2^64) (input : src+n < 2^64) (apart : dst+n ≤ src ∨ src+n ≤ dst) :
    let after := copyBytes m src dst n
    serve host ret (.tail 0x12000 a, m) = (execute rv code 17 43 (host a after)).drive after := by
  dsimp only
  rw [serve, if_neg (Ne.symm valid.copy), toPtr, fromPtr, count,
    if_pos ⟨rfl, out, Nat.le_of_lt input, apart⟩, resume, link]
  rfl

theorem serve_fill {host : Host} {ret src dst n : Nat} {a : Registers} (m : RAM)
    (valid : host.Valid ret) (link : a 1 = address 23)
    (toPtr : a 10 = dst) (byte : a 11 = (m src).toNat) (count : a 12 = n)
    (out : dst+n ≤ 2^64) :
    let after := fill m src dst n
    serve host ret (.tail 0x12004 a, m) = (execute rv code 14 46 (host a after)).drive after := by
  dsimp only
  rw [serve, if_neg (Ne.symm valid.set), if_neg (fun h => (by decide : 0x12004 ≠ 0x12000) h.1),
    toPtr, byte, count, if_pos ⟨rfl, out⟩, show (m src).toNat.toUInt8 = m src by simp, resume, link]
  rfl

theorem extend_count {n : Nat} (small : n < 2^31) :
    rv.right (rv.left n 32) 32 = n := by
  change ((n <<< 32) % 2^64) >>> 32 = n
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

end RegScript.RVCopyLiterals
