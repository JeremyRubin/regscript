import ZstdPrefix

/-! If the prefix reader returned a nonzero direct size, the last
  memory action initializes Output.tape to NULL. This rules out the
  scheduled-block loop without a separate assumption on the tape. -/
namespace RegScript.RV64.SailProof.ZstdOp

open RVPrefix
open WordEncoding (Byte)
open Zstd.Native

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {body : List Byte} {p tape base size : Nat}

private theorem parsedSize (result : prefixResult base body = size) (nz : size ≠ 0) :
    base ≠ 0 ∧ body.length < 4000000 ∧ ∃ tail, prefixLength body = some (size, tail) := by
  unfold prefixResult at result
  split at result
  · omega
  rename_i valid
  cases ok : readPrefix body with
  | none => rw [ok] at result; exact (nz result.symm).elim
  | some h =>
    rw [ok] at result
    change h.size = size at result
    subst size
    simp only [readPrefix, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, fits, ⟨n, tail⟩, parsed, done⟩ := ok
    rw [guard] at fits
    split at fits
    case isFalse => contradiction
    rename_i bound
    have eq : h.size = n := by
      simp only [finishPrefix, bind, Option.bind_eq_some_iff] at done
      obtain ⟨_, _, _, _, rest⟩ := done
      split at rest <;> simp only [Option.bind_eq_some_iff] at rest
      · obtain ⟨_, _, _, _, _, _, last⟩ := rest
        cases last; rfl
      obtain ⟨_, _, last⟩ := rest
      cases last; rfl
    rw [eq]
    exact ⟨valid, bound, tail, parsed⟩

private theorem checkedTail (p tape base size minimum : Nat) (body : List Byte)
    (big : minimum ≤ size) (small : size ≤ 131072) :
    checkedEvents p tape base size minimum body = [.write 8 tape 0] := by
  rw [checkedEvents, if_neg (by omega), if_pos (by omega)]

private theorem tagTail (p tape base : Nat) (b : Byte) (bs tail : List Byte)
    (length : prefixLength (b::bs) = some (size, tail)) (nz : size ≠ 0) (small : size ≤ 131072) :
    ∃ pre, tagEvents p tape base b.toNat bs = pre ++ [.write 8 tape 0] := by
  change (do
    guard (b.toNat ≠ 255)
    if b.toNat < 253 then return (b.toNat, bs)
    extendedSize (if b.toNat = 253 then RestrictedC.prefixProgram.short
      else RestrictedC.prefixProgram.long) bs) = some (size, tail) at length
  rw [guard] at length
  split at length
  case isFalse => contradiction
  rename_i allowed
  by_cases first : b.toNat < 253
  · rw [if_pos first] at length
    have eq : b.toNat = size := congrArg Prod.fst (Option.some.inj length)
    rw [tagEvents, if_neg (by omega), if_pos first]
    exact ⟨[], rfl⟩
  rw [if_neg first] at length
  rw [tagEvents, if_neg (by omega), if_neg first]
  by_cases short : b.toNat = 253
  · rw [if_pos short] at length
    change extendedSize RestrictedC.prefixProgram.short bs = some (size, tail) at length
    match bs with
    | [] | [_] => contradiction
    | a::c::xs =>
      let n := le16 a.toNat c.toNat
      change (do guard (253 ≤ n); return (n, xs)) = some (size, tail) at length
      rw [guard] at length
      split at length
      case isFalse => contradiction
      have eq : n = size := congrArg Prod.fst (Option.some.inj length)
      rw [short, lengthEvents, checkedTail _ _ _ _ _ _ (by assumption) (show n ≤ 131072 by omega)]
      exact ⟨[.write 8 p (base+3), .write 8 (p+8) xs.length, .read 1 base 253,
        .read 1 (base+2) c.toNat, .read 1 (base+1) a.toNat], rfl⟩
  have := b.isLt
  have long : b.toNat = 254 := by omega
  rw [if_neg short] at length
  change extendedSize RestrictedC.prefixProgram.long bs = some (size, tail) at length
  match bs with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a::c::d::e::xs =>
    let n := le32 a.toNat c.toNat d.toNat e.toNat
    change (do guard (65536 ≤ n); return (n, xs)) = some (size, tail) at length
    rw [guard] at length
    split at length
    case isFalse => contradiction
    have eq : n = size := congrArg Prod.fst (Option.some.inj length)
    rw [long, lengthEvents, checkedTail _ _ _ _ _ _ (by assumption) (show n ≤ 131072 by omega)]
    exact ⟨[.write 8 p (base+5), .write 8 (p+8) xs.length, .read 1 base 254,
      .read 1 (base+2) c.toNat, .read 1 (base+1) a.toNat, .read 1 (base+4) e.toNat,
      .read 1 (base+3) d.toNat], rfl⟩

theorem noTape (m : RAM) (p tape : Nat) (result : prefixResult base body = size)
    (nz : size ≠ 0) (small : size ≤ 131072) :
    readLE (applyStores (events body p tape base) m) 8 tape = 0 := by
  obtain ⟨valid, short, tail, length⟩ := parsedSize result nz
  cases body with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨pre, eq⟩ := tagTail p tape base b bs tail length nz small
    rw [events.eq_def, if_neg valid, if_neg (by omega)]
    dsimp only
    rw [eq]
    simp only [applyStores, stores_append]
    exact read_store _ _ _ _ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
