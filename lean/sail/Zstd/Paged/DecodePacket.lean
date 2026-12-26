import Zstd.Paged.DecodeParse

/-! The paged capacity forces a five-byte CompactSize. Recover the
    exact tape and payload split from the successful native parser. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Zstd.Native RVPrefix

structure Packet (input : List Byte) (n : Nat) (p : Zstd.Prefix) : Prop where
  accepted : readPrefix input = some p
  bound : input.length < 4000000
  size : p.size = n
  tape : p.tape.length = (bitsFor n+7)/8
  nonempty : 0 < p.payload.length
  shape : ∃ a b c d : Byte, le32 a.toNat b.toNat c.toNat d.toNat = n ∧
    input = 254::a::b::c::d::(p.tape ++ p.payload)

variable {input tail : List Byte} {n ptr tape src : Nat} {p : Zstd.Prefix}

private theorem longSize (cap : Capacity n) (got : prefixLength input = some (n,tail)) :
    ∃ a b c d : Byte, le32 a.toNat b.toNat c.toNat d.toNat = n ∧ input = 254::a::b::c::d::tail := by
  have := cap.1
  cases input with
  | nil => contradiction
  | cons tag rest =>
    change (do
      guard (tag.toNat ≠ 255)
      if tag.toNat < 253 then return (tag.toNat, rest)
      extendedSize (if tag.toNat = 253 then RestrictedC.prefixProgram.short
        else RestrictedC.prefixProgram.long) rest) = some (n,tail) at got
    rw [guard] at got
    split at got
    case isFalse => contradiction
    by_cases short : tag.toNat < 253
    · rw [if_pos short] at got
      have := (Prod.mk.inj (Option.some.inj got)).1
      omega
    rw [if_neg short] at got
    by_cases medium : tag.toNat = 253
    · rw [if_pos medium] at got
      change extendedSize RestrictedC.prefixProgram.short rest = some (n,tail) at got
      match rest with
      | [] | [_] => contradiction
      | a::b::xs =>
        change (do guard (253 ≤ le16 a.toNat b.toNat); return (le16 a.toNat b.toNat,xs)) =
          some (n,tail) at got
        rw [guard] at got
        split at got
        case isFalse => contradiction
        have := (Prod.mk.inj (Option.some.inj got)).1
        have := le16_lt a.isLt b.isLt
        omega
    rw [if_neg medium] at got
    change extendedSize RestrictedC.prefixProgram.long rest = some (n,tail) at got
    match rest with
    | [] | [_] | [_,_] | [_,_,_] => contradiction
    | a::b::c::d::xs =>
      let val := le32 a.toNat b.toNat c.toNat d.toNat
      change (do guard (65536 ≤ val); return (val,xs)) = some (n,tail) at got
      rw [guard] at got
      split at got
      case isFalse => contradiction
      obtain ⟨eq,rfl⟩ := Prod.mk.inj (Option.some.inj got)
      have long : tag.toNat = 254 := by have := tag.isLt; omega
      exact ⟨a,b,c,d,eq,by rw [show tag = 254 from BitVec.toNat_inj.mp long]⟩

private theorem splitTape (ok : finishPrefix n tail = some p) :
    n = p.size ∧ p.tape.length = (bitsFor n+7)/8 ∧
    0 < p.payload.length ∧ tail = p.tape ++ p.payload := by
  simp only [finishPrefix, bind, Option.bind_eq_some_iff, guard] at ok
  obtain ⟨_,_,_,guardSize,rest⟩ := ok
  split at guardSize
  case isFalse => contradiction
  rename_i enough
  split at rest <;> simp only [Option.bind_eq_some_iff] at rest
  · obtain ⟨_,_,_,_,_,payload,done⟩ := rest
    cases done
    split at payload
    case isFalse => contradiction
    rename_i live
    exact ⟨rfl,(List.length_take).trans (Nat.min_eq_left enough),
      Nat.pos_of_ne_zero live.1,(List.take_append_drop ..).symm⟩
  obtain ⟨_,payload,done⟩ := rest
  cases done
  split at payload
  case isFalse => contradiction
  rename_i live
  exact ⟨rfl,(List.length_take).trans (Nat.min_eq_left enough),
    Nat.pos_of_ne_zero live.1,(List.take_append_drop ..).symm⟩

theorem packet (cap : Capacity n) (result : prefixResult src input = n) :
    src ≠ 0 ∧ ∃ p, Packet input n p := by
  have := cap.1
  unfold prefixResult at result
  split at result
  · omega
  rename_i nz
  cases ok : readPrefix input with
  | none => rw [ok] at result; change 0 = n at result; omega
  | some p =>
    rw [ok] at result
    change p.size = n at result
    have parse := ok
    simp only [readPrefix, bind, Option.bind_eq_some_iff] at parse
    obtain ⟨_,fits,⟨k,xs⟩,len,finish⟩ := parse
    dsimp only at finish
    obtain ⟨size,tape,live,split⟩ := splitTape finish
    have val := size.trans result
    rw [val] at tape len
    rw [guard] at fits
    split at fits
    case isFalse => contradiction
    rename_i bound
    rw [split] at len
    exact ⟨nz,p,ok,bound,result,tape,live,longSize cap len⟩

theorem Packet.length (h : Packet input n p) :
    input.length = 5+p.tape.length+p.payload.length := by
  obtain ⟨_,_,_,_,_,shape⟩ := h.shape
  rw [shape]
  simp only [List.length_cons,List.length_append]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
