import RegScript.CSource.Directory.Header
import RegScript.CSource.Memory.Input

namespace RegScript.CSource.DequeHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open RestrictedC.Verifier.Walk (headerRules HeaderRules)

/-- Execute the two stores and short-circuit header checks. Preserve
the raw word until the caller interprets the sentinel. -/
private def fields (p : Plan) (read32 : σ → Option (Nat × σ)) (byte : Nat) (rest : σ) :
    Option (Nat × Nat × σ) := do
  let count := byte &&& p.bankMask
  if count > p.maxBanks then none else
    if byte &&& p.flag = 0 then return (count,p.initial,rest)
    else
      let (amount,tail) ← read32 rest
      if amount > p.maxCharge then none else return (count,amount,tail)

private theorem fields_eq (byte : Nat) (rest : List Compute.Byte) :
    fields plan Header.readU32 byte rest =
      headerRules.read byte 64 4000000 Header.nativeU32 rest := by
  have parsed : plan = ⟨127,4294967295,64,128,4000000⟩ := by rfl
  rw [parsed]
  unfold fields HeaderRules.read
  rw [Header.read_u32_eq]
  cases value : Header.readU32 rest with
  | none => rfl
  | some pair =>
    obtain ⟨n,t⟩ := pair
    by_cases fits : n ≤ 4000000
    · simp [headerRules, Option.filter_some, fits, Nat.not_lt_of_ge fits]
      rfl
    · simp [headerRules, Option.filter_some, fits, Nat.lt_of_not_ge fits]
      rfl

/-- The final comparison uses the position left by the contribution
read. The directory continues from that same reader. -/
def atCursor (p : Plan) (memory : Bytes) (r : Reader) : Option (Compute.Header × Reader) := do
  let (byte,r) ← Reader.byte? memory r
  let (count,word,r) ← fields p (Reader.word? memory) byte.toNat r
  guard (r.pos < r.len)
  return (⟨count,if word = 4294967295 then none else some word⟩,r)

private theorem finish_bind {memory : Bytes} {sizeMax : Nat} {r : Reader}
    (live : r.Live memory sizeMax) (count word : Nat)
    {f : Compute.Header × Reader → Option α} {g : Compute.Header × List Compute.Byte → Option α}
    (step : ∀ h, f (h,r) = g (h,r.wire memory)) :
    (do guard (r.pos < r.len)
        f (⟨count,if word = 4294967295 then none else some word⟩,r)) =
    ((if (r.wire memory).isEmpty then none else
        some (⟨count,if word = headerRules.sentinel then none else some word⟩,r.wire memory)) >>= g) := by
  have avail : (r.wire memory).isEmpty = decide (r.len ≤ r.pos) := by
    rw [Reader.wire,List.isEmpty_map]
    have len := Reader.unread_length live
    cases xs : r.unread memory <;> rw [xs] at len <;> simp at len ⊢ <;> omega
  rw [avail, show headerRules.sentinel = 4294967295 from rfl]
  by_cases fits : r.pos < r.len
  · simp [guard,fits,Nat.not_le_of_gt fits,step]
  · simp [guard,fits,Nat.le_of_not_gt fits,failure]

theorem bind_eq {memory : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live memory sizeMax)
    {f : Compute.Header × Reader → Option α} {g : Compute.Header × List Compute.Byte → Option α}
    (step : ∀ h next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (h,next) = g (h,next.wire memory)) :
    (atCursor plan memory r >>= f) = (Compute.readHeader (r.wire memory) >>= g) := by
  rw [atCursor,Reader.wire,← Header.read_header_eq]
  have first := Reader.byte_spec live
  cases xs : r.unread memory with
  | nil =>
    rw [xs] at first
    cases got : Reader.byte? memory r <;> rw [got] at first <;> cases first
    rfl
  | cons b rest =>
    rw [xs] at first
    cases got : Reader.byte? memory r with
    | none => rw [got] at first; cases first
    | some pair =>
      obtain ⟨v,t⟩ := pair
      have span : t.toSpan = r.toSpan := by rw [Reader.byte_next got]; rfl
      rw [got] at first
      cases first with
      | some pair =>
        obtain ⟨rfl,valid,rfl⟩ := pair
        simp only [Header.nativeHeader,List.map_cons,bind,Option.bind_some,Option.bind_assoc,pure]
        rw [← fields_eq]
        simp only [fields,bind,show v.toFin.val = v.toNat from rfl]
        split
        · rfl
        · split
          · exact finish_bind valid _ _ (fun h => step h t valid span)
          · simp only [Option.bind_assoc]
            apply Reader.word_bind valid
            intro amount next nextLive same
            dsimp only
            split
            · rfl
            · exact finish_bind nextLive _ _ (fun h => step h next nextLive (same.trans span))

def execute (p : Plan) (program : Bytes) : Option (Compute.Header × List Compute.Byte) := do
  let (h,r) ← atCursor p program (Reader.start program)
  return (h,r.wire program)

def read := execute plan

theorem read_eq (program : Bytes) :
    read program = Compute.readHeader (program.map UInt8.toFin) := by
  have same := bind_eq (Reader.start_live program) (f := fun p => some (p.1,p.2.wire program))
    (g := some) (fun _ _ _ _ => rfl)
  rw [Reader.start_wire] at same
  unfold read execute
  exact same.trans (by cases Compute.readHeader (program.map UInt8.toFin) <;> rfl)

theorem round_trip (program : Bytes) :
    (decode (RestrictedC.Verifier.Walk.rsDirectoryHeader.tree false)).map (fun p => execute p program) =
      some (read program) := by
  rw [← source_eq, show decode source = some plan from (Option.some_get decoded).symm]
  rfl

end RegScript.CSource.DequeHeader
