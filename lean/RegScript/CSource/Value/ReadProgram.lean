import RegScript.CSource.Value.ReadLoop
import RegScript.CSource.Dispatch.Switch
import RegScript.CSource.Value.Parser
import RegScript.CSource.Hash.Parser
import RegScript.CSourceHashAlgorithms

namespace RegScript.CSource.WordLoop
open RestrictedC.Verifier Clang

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def step (v : UInt64) (b : UInt8) := (v <<< (8 : UInt64)) ||| b.toUInt64

private def test (bs : Bytes) (j _ : UInt64) : Option UInt64 :=
  some (if decide (j < bs.length.toUInt64) then 1 else 0)

private def update (bs : Bytes) (j v : UInt64) : Option UInt64 := do
  let b ← (do return (← bs[j.toNat]?).toUInt64)
  return (v <<< (8 : UInt64)) ||| b

private def inc (j : UInt64) : Option UInt64 := some (j+1)

private def fold (bs : Bytes) := Counted.loop (test bs) (update bs) inc 0 0 bs.length

/-- The two full parser results are the functions used below. -/
theorem programs :
    Clang.read Value.importedReadUint = Dispatch.lookup "read_uint" ∧
    Clang.read Hash.importedReadInteger = Dispatch.lookup "read_integer" :=
  ⟨Release.value_read _ (List.getElem_mem (l := Release.value) (n := 4) (by decide)),
   Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 3) (by decide))⟩

private theorem direct_body (bs : Bytes) :
    (Dispatch.lookup "read_uint").bind (direct bs) = fold bs := by
  change (fold bs).bind some = fold bs
  simp

private theorem checked_body (bs : Bytes) :
    (Dispatch.lookup "read_integer").bind (checked bs) =
      if bs.length.toUInt64 > 8 then some (0,none)
      else (do return (1,some (← fold bs))) := by
  change (if (if decide (bs.length.toUInt64 > 8) then (1 : UInt64) else 0) != 0
    then some (0,none) else (do return (1,some (← fold bs)))) = _
  by_cases h : bs.length.toUInt64 > 8 <;> simp [h]

private theorem remaining (bs : Bytes) (size : bs.length < 2^64)
    (fuel : Nat) (j v : UInt64) (len : j.toNat + fuel = bs.length) :
    Counted.loop (test bs) (update bs) inc j v fuel = some ((bs.drop j.toNat).foldl step v) := by
  have bound : bs.length.toUInt64.toNat = bs.length := Nat.mod_eq_of_lt size
  induction fuel generalizing j v with
  | zero =>
    have done : bs.length ≤ j.toNat := by omega
    rw [Counted.loop,List.drop_eq_nil_of_le done]
    simp [test,UInt64.lt_iff_toNat_lt,bound,Nat.not_lt.mpr done]
  | succ n ih =>
    have inside : j.toNat < bs.length := by omega
    have next : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add,UInt64.toNat_one,Nat.mod_eq_of_lt (by omega)]
    have recStep := ih (j+1) (step v bs[j.toNat]) (by omega)
    rw [next] at recStep
    rw [Counted.loop]
    simp [test,UInt64.lt_iff_toNat_lt,bound,inside,update,inc]
    rw [List.drop_eq_getElem_cons inside]
    exact recStep

private theorem folded (bs : Bytes) (size : bs.length < 2^64) : fold bs = some (BaseValue.readUint bs) := by
  exact remaining bs size bs.length 0 0 (by simp)

/-- Local accumulation uses the same modular result as the release
reader even on spans wider than a word. -/
theorem read_uint (bs : Bytes) (size : bs.length < 2^64) :
    (Clang.read Value.importedReadUint).bind (direct bs) = some (BaseValue.readUint bs) := by
  rw [programs.1,direct_body,folded bs size]

/-- C status and writes agree separately with the hash interpreter.
An oversized span returns false with no store. -/
theorem read_integer (bs : Bytes) (size : bs.length < 2^64) :
    (Clang.read Hash.importedReadInteger).bind (checked bs) =
      some ((if (HashExec.readInteger bs).isSome then 1 else 0),HashExec.readInteger bs) := by
  have bound : bs.length.toUInt64.toNat = bs.length := Nat.mod_eq_of_lt size
  have wide : bs.length.toUInt64 > 8 ↔ 8 < bs.length := by
    change 8 < bs.length.toUInt64 ↔ _
    rw [UInt64.lt_iff_toNat_lt,bound]
    rfl
  rw [programs.2,checked_body,folded bs size,HashExec.readInteger,WordRead.shared]
  by_cases short : bs.length ≤ 8
  · rw [if_neg (mt wide.mp (Nat.not_lt.mpr short)),if_pos short]
    rfl
  · rw [if_pos (wide.mpr (Nat.lt_of_not_ge short)),if_neg short]
    rfl

/-- The release interpreter runs the already imported bodies. Use
the checked parser equalities to justify those lookups once. -/
def operand (bs : Bytes) : Option UInt64 :=
  (Dispatch.lookup "read_uint").bind (direct bs)

theorem operand_eq (bs : Bytes) (short : bs.length ≤ 8) :
    operand bs = some (BaseValue.readUint bs) := by
  rw [operand,← programs.1,read_uint bs (by omega)]

/-- Reject lengths outside the LP64 domain of a C span before
representing its length as a size_t. The C test handles the rest. -/
def index (bs : Bytes) : Option UInt64 := do
  guard (bs.length < 2^64)
  let (status,out) ← (Dispatch.lookup "read_integer").bind (checked bs)
  guard (status != 0)
  out

theorem index_eq (bs : Bytes) : index bs = HashExec.readInteger bs := by
  by_cases size : bs.length < 2^64
  · rw [index,← programs.2,read_integer bs size]
    cases HashExec.readInteger bs <;> simp [guard,size]
  · simp [index,guard,size,HashExec.readInteger,WordRead.shared,
      show ¬ bs.length ≤ 8 from by omega]

end RegScript.CSource.WordLoop
