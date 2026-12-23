import RegScript.CSource.Directory.Header
import RegScript.CSource.Memory.Input

namespace RegScript.CSource.DequeHeader

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open RestrictedC.Verifier.Walk (headerRules HeaderRules)

private def counts (p : Plan) (memory : Bytes) (code word : Nat) (r : Reader) :
    Option (Compute.Header × Reader) := do
  let declared := if word = p.initial then none else some word
  if code < p.escape then return (⟨code &&& p.regionMask, code >>> p.shift, declared⟩, r)
  let (n,next) ← Reader.byte? memory r
  let regions := code - p.escape
  if regions ≥ p.threshold ∨ n.toNat ≥ p.threshold ∨
      (regions = p.exception ∧ n.toNat = p.exception) then
    return (⟨regions, n.toNat, declared⟩, next)
  else none

def atCursor (p : Plan) (memory : Bytes) (r : Reader) : Option (Compute.Header × Reader) := do
  let (byte,r) ← Reader.byte? memory r
  let code := byte.toNat &&& p.mask
  if byte.toNat &&& p.flag = 0 then counts p memory code p.initial r
  else
    let (amount,next) ← Reader.word? memory r
    if amount ≤ p.maxCharge then counts p memory code amount next else none

private theorem counts_bind {memory : Bytes} {sizeMax : Nat} {r : Reader}
    (live : r.Live memory sizeMax) (code word : Nat)
    {f : Compute.Header × Reader → Option α} {g : Compute.Header × List Compute.Byte → Option α}
    (step : ∀ h next, Reader.Live next memory sizeMax → next.toSpan = r.toSpan →
      f (h,next) = g (h,next.wire memory)) :
    (counts plan memory code word r >>= f) =
      (Header.nativeCounts code word (r.wire memory) >>= g) := by
  rw [plan_eq]
  simp only [counts, Header.nativeCounts, show headerRules.sentinel = 4294967295 from rfl]
  split
  · exact step _ r live rfl
  · have first := Reader.byte_spec live
    rw [Reader.wire]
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
          simp only [List.map_cons,bind,Option.bind_some,pure,show v.toFin.val = v.toNat from rfl]
          split
          · exact step _ t valid span
          · rfl

private theorem capped_bind (xs : Option (Nat × σ)) (f : Nat × σ → Option α) :
    ((xs.filter (fun v => v.1 ≤ 4000000)).bind f) =
      xs.bind (fun v => if v.1 ≤ 4000000 then f v else none) := by
  cases xs with
  | none => rfl
  | some v => by_cases cap : v.1 ≤ 4000000 <;> simp [Option.filter_some, cap]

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
        simp only [Header.nativeHeader,List.map_cons,bind,Option.bind_some,Option.bind_assoc]
        simp only [HeaderRules.contribution, show v.toFin.val = v.toNat from rfl,
          show plan.flag = headerRules.declaredBit from rfl, Header.read_u32_eq]
        split
        · exact counts_bind valid _ _ (fun h next live same => step h next live (same.trans span))
        · simp only [Option.bind_assoc, capped_bind, show plan.maxCharge = 4000000 from rfl]
          apply Reader.word_bind valid
          intro amount next nextLive same
          dsimp only
          split
          · exact counts_bind nextLive _ _ (fun h u hu eq => step h u hu (eq.trans (same.trans span)))
          · rfl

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
