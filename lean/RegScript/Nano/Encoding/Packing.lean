import RegScript.Nano.Values.Fields
import RegScript.Nano.Program.Opcode
import RegScript.SpecializeService

namespace RegScript.NanoBase.Packing
open Arithmetic VM

private def le (a b : Nat) := !(lt b a)
private theorem le_eq (a b : Nat) : le a b = decide (a ≤ b) := by
  by_cases h : b < a <;> simp [le, h, show a ≤ b ↔ ¬b < a by omega]

private def magnitude (n : Nat) (negative : Bool) : Bytes :=
  let sign : UInt8 := if negative then 128 else 0
  if lt n 128 then [n.toUInt8 ||| sign]
  else if lt n 256 then [n.toUInt8, sign]
  else n.toUInt8 :: magnitude (n/256) negative
termination_by n
decreasing_by simp_all; omega

private theorem magnitude_eq (n : Nat) (neg : Bool) :
    magnitude n neg = PolicyNumber.encodeMagnitude n neg := by
  rw [magnitude, PolicyNumber.encodeMagnitude]
  simp only [lt_eq, decide_eq_true_eq]
  split <;> first | rfl | split <;> first | rfl | rw [magnitude_eq]
termination_by n
decreasing_by omega

private def encode (x : Int) := if x = 0 then [] else magnitude x.natAbs (x < 0)
private theorem encode_eq (x : Int) : encode x = PolicyNumber.encode x := by simp [encode, PolicyNumber.encode, magnitude_eq]

private def decode (bs : Bytes) : Int :=
  match bs.reverse with
  | [] => 0
  | top :: rest =>
    let m := rest.foldl (fun n b => add (n <<< 8) b.toNat) (top.toNat % 128)
    if le 128 top.toNat then -(Int.ofNat m) else Int.ofNat m

private theorem decode_eq (bs : Bytes) : decode bs = PolicyNumber.decode bs := by
  cases h : bs.reverse <;> simp [h, decode, PolicyNumber.decode, le_eq, Nat.shiftLeft_eq]

private def number (bs : Bytes) : Option Nat := do
  guard (le bs.length 5)
  let x := decode bs
  guard (0 ≤ x && bytesEq (encode x) bs)
  return x.toNat

private theorem number_eq : number = PolicyNumber.timelockAmount := by
  funext bs
  simp [number, PolicyNumber.timelockAmount, decode_eq, encode_eq, bytesEq_eq, le_eq]

def timelock (ctx : Context) (op : UInt8) (v : Bytes) : Option Unit := do
  let n ← number v
  let l := ctx.lockTime.toNat
  let s := ctx.sequence.toNat
  match op with
  | 0x11 => guard (s != 0xffffffff && le n l && lt l 500000000)
  | 0x1c => guard (s != 0xffffffff && le 500000000 n && le n l)
  | 0x12 | 0x1d =>
    guard (le 2 (modInt ctx.version (2^32)).toNat && lt s (2^31))
    guard (s.testBit 22 == byteEq op 0x1d && le n (s%65536))
  | _ => none

theorem timelock_eq : timelock = VM.timelock := by
  funext ctx op v
  unfold timelock VM.timelock
  rw [number_eq]
  by_cases a : op = 0x11 <;> by_cases b : op = 0x1c <;> by_cases c : op = 0x12 <;>
    by_cases d : op = 0x1d <;> simp_all [le_eq, modInt_eq, byteEq_eq]

private def encodeBits (w : UInt64) := encode (CPolicyArithmetic.signed w)

private theorem encodeBits_eq : encodeBits = CPolicyEncode.encodeBits := by
  funext w
  rw [encodeBits, encode_eq, CPolicyEncode.encode_signed]

private def digit (acc : UInt64) (b : UInt8) := (add (acc.toNat <<< 8) b.toNat).toUInt64

private theorem digit_eq : digit = CPolicyWord.appendDigit := by
  funext acc b
  apply UInt64.toNat_inj.mp
  simp [digit, CPolicyWord.appendDigit, UInt64.toNat_add, UInt64.toNat_mul, Nat.shiftLeft_eq,
    Nat.add_mod, Nat.mul_mod]

specialize_service decodeBits from CPolicyWord.decodeBits using digit_eq
specialize_service unpack from ReleaseWords.unpack using decodeBits_eq, encodeBits_eq, Fields.unsigned_eq

private def magnitudeLE (n : Nat) : Bytes :=
  if lt n 1 then [] else n.toUInt8 :: magnitudeLE (n/256)
termination_by n
decreasing_by simp_all; omega

private theorem magnitudeLE_eq : magnitudeLE = ReleaseWords.magnitudeLE := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [magnitudeLE, ReleaseWords.magnitudeLE]
    by_cases z : n = 0 <;> simp [z]
    rw [ih]; omega

specialize_service pack from ReleaseWords.pack using encodeBits_eq, magnitudeLE_eq

def compact (x : UInt64) : Bytes := Auth.compact x.toNat

theorem compact_eq : compact = ReleaseWords.compact := by
  funext x
  simp [compact, Auth.compact_eq, Host.compact, ReleaseWords.compact, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, ReleaseWords.word, VM.bigEndian, Host.le, List.map_reverse]
  simp only [show (x.toNat < 65536) ↔ x.toNat ≤ 65535 by omega,
    show (x.toNat < 4294967296) ↔ x.toNat ≤ 4294967295 by omega]

def word (n : Nat) := Auth.le 8 n
theorem word_eq : word = ReleaseWords.word := by
  funext n
  simp [word, Auth.le_eq, Host.le, ReleaseWords.word, VM.bigEndian, List.map_reverse]

specialize_service boundary from ReleaseWords.boundary using compact_eq, pack_eq, unpack_eq, Fields.unsigned_eq, word_eq

end RegScript.NanoBase.Packing
