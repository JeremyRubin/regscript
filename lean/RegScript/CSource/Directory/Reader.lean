import RegScript.CSource.Directory.Header
import RegScript.CSourceReaderCore
import RegScript.Header

namespace RegScript.CSource.DequeHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open RestrictedC.Verifier.Walk (headerRules HeaderRules)

/-- Execute the two stores and short-circuit header checks. Preserve
the raw word until the caller interprets the sentinel. -/
private def fields (p : Plan) (byte : Nat) (rest : List Compute.Byte) :
    Option (Nat × Nat × List Compute.Byte) := do
  let count := byte &&& p.bankMask
  if count > p.maxBanks then none else
    if byte &&& p.flag = 0 then return (count,p.initial,rest)
    else
      let (amount,tail) ← Header.nativeU32 rest
      if amount > p.maxCharge then none else return (count,amount,tail)

private theorem fields_eq (byte : Nat) (rest : List Compute.Byte) :
    fields plan byte rest =
      headerRules.read byte 64 4000000 Header.nativeU32 rest := by
  have parsed : plan = ⟨127,4294967295,64,128,4000000⟩ := by rfl
  rw [parsed]
  unfold fields HeaderRules.read
  cases value : Header.nativeU32 rest with
  | none => rfl
  | some pair =>
    obtain ⟨n,t⟩ := pair
    by_cases fits : n ≤ 4000000
    · simp [headerRules, Option.filter_some, fits, Nat.not_lt_of_ge fits]
      rfl
    · simp [headerRules, Option.filter_some, fits, Nat.lt_of_not_ge fits]
      rfl

/-- Admission and directory scanning start at byte zero and discard
the reader and both partial stores on failure. The last comparison
of pos with len asks whether any unread bytes remain. -/
def execute (p : Plan) (program : Bytes) : Option (Compute.Header × List Compute.Byte) := do
  let (byte,r) ← Reader.byte? program ⟨⟨some 0,program.length⟩,0⟩
  let (count,word,tail) ← fields p byte.toNat ((r.unread program).map UInt8.toFin)
  if tail.isEmpty then none else
    return (⟨count,if word = 4294967295 then none else some word⟩,tail)

def read := execute plan

theorem read_eq (program : Bytes) :
    read program = Compute.readHeader (program.map UInt8.toFin) := by
  rw [← Header.read_header_eq]
  cases program with
  | nil => rfl
  | cons byte tail =>
    have first : Reader.byte? (byte :: tail) ⟨⟨some 0,(byte :: tail).length⟩,0⟩ =
        some (byte,⟨⟨some 0,(byte :: tail).length⟩,1⟩) := by rfl
    have rest : Reader.unread ⟨⟨some 0,(byte :: tail).length⟩,1⟩ (byte :: tail) = tail := by
      simp [Reader.unread]
    simp only [read, execute, first, rest, fields_eq, bind, Option.bind_some]
    rfl

theorem round_trip (program : Bytes) :
    (decode (RestrictedC.Verifier.Walk.readDequeHeader.tree false)).map (fun p => execute p program) =
      some (read program) := by
  rw [← source_eq, show decode source = some plan from (Option.some_get decoded).symm]
  rfl

end RegScript.CSource.DequeHeader
