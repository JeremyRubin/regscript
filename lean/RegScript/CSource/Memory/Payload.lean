import RegScript.CSourceReaderCore

namespace RegScript.CSource.Reader

/-- Obtain the bytes through the nonnull RsSpan output of rs_take. -/
def payload (r : Reader) (memory : Bytes) (width : Nat) : Option (Bytes × Reader) := do
  let (ok, next, span) := Reader.take width r (some ⟨none, 0⟩)
  guard ok
  let slice ← span
  return ((memory.drop (slice.data.getD 0)).take slice.len, next)

theorem payload_step {r : Reader} {memory : Bytes} {sizeMax : Nat} (h : r.Live memory sizeMax)
    (w : Nat) : payload r memory w = if w ≤ (r.unread memory).length then
      some ((r.unread memory).take w, r.skip w) else none := by
  rw [Reader.unread_length h]
  by_cases fit : w ≤ r.len - r.pos <;> simp [payload, Reader.take_eq, fit, guard,
    Reader.borrowed_bytes h, Option.bind_eq_bind, failure, Alternative.failure]

end RegScript.CSource.Reader
