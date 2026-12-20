import RegScript.CSource.Hash.Chain
import RegScript.CSource.Hash.Rounds
import RegScript.CSource.Hash.Digest
import RegScript.CSource.Value.Read
import RegScript.CSource.Hash.PathBounds
import RegScript.CHashRounds
import RegScript.SLHPath

namespace RegScript.CSource.HashExec
open VM

def digestN (ctx : Context) (parts : List Bytes) (width : Nat) : Option Bytes :=
  (Digest.call ctx .sha256 parts).map (List.take width)

theorem digestN_eq (ctx : Context) (parts : List Bytes) (width : Nat) :
    digestN ctx parts width = hashN ctx width parts.flatten := by
  unfold digestN
  rw [Digest.call_eq]
  by_cases size : (ctx.sha256 parts.flatten).length = 32 <;>
    simp [hashN, Digest.Algorithm.run, Digest.Algorithm.width, size, guard, failure]

/-- hash.c loads its unsigned index by the same word shift and byte OR
as read_uint, rejecting any input wider than the machine word. -/
def readInteger (bs : Bytes) : Option UInt64 :=
  if bs.length ≤ WordRead.integer.1 then some (WordRead.integer.2.run bs) else none

theorem readInteger_eq (bs : Bytes) : (readInteger bs).map UInt64.toNat =
    if bs.length ≤ 8 then some (unsigned bs) else none := by
  rw [readInteger, WordRead.shared]
  change (if bs.length ≤ 8 then some (BaseValue.readUint bs) else none).map _ = _
  by_cases bound : bs.length ≤ 8 <;> simp [bound, BaseValue.readUint_eq]

def counterWidth (packed : UInt8) := 1 + (packed.toNat >>> 5)
def nodeSize (packed : UInt8) := 1 + (packed.toNat &&& 31)

theorem width_eq (packed : UInt8) : counterWidth packed = packed.toNat / 32 + 1 := by
  simp [counterWidth, Nat.shiftRight_eq_div_pow, Nat.add_comm]

theorem node_eq (packed : UInt8) : nodeSize packed = packed.toNat % 32 + 1 := by
  rw [nodeSize, show 31 = 2^5-1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm]

def rounds (ctx : Context) (parts : List Bytes) (width size first : Nat) :
    Nat → Bytes → Option Bytes
  | 0, state => some state
  | n+1, state => do
    let counter := ChainRound.counter width first
    let next ← digestN ctx (parts ++ [counter,state]) size
    rounds ctx parts width size (first+1) n next

theorem rounds_eq (ctx : Context) (parts : List Bytes) (width size first n : Nat) (state : Bytes)
    (positive : 1 ≤ width) (width8 : width ≤ 8) (endBound : first+n ≤ 255) :
    rounds ctx parts width size first n state = chainRounds ctx parts.flatten width size first n state := by
  induction n generalizing first state with
  | zero => rfl
  | succ n ih =>
    have cast : first.toUInt8.toNat = first := Nat.mod_eq_of_lt (by omega)
    have counter := VM.CCrypto.chain_counter first.toUInt8 (width-1)
    rw [cast, Nat.sub_add_cancel positive] at counter
    simp only [rounds, ChainRound.counter_eq width first width8,
      chainRounds, digestN_eq, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, ← counter, List.append_assoc]
    exact congrArg (Option.bind _) (funext fun next => ih _ _ (by omega))

end RegScript.CSource.HashExec
