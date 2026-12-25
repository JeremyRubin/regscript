import VerifierCompact
import InputStreamPayload

/-! Reuse the CompactSize leaf on the witness reader. Earlier reads
  need no retained mapping or byte-content hypothesis. -/
namespace RegScript.RV64.SailProof

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight RVReader

variable {s : Cpu} {v : Registers} {m : RAM} {domain : Nat → Prop}
  {fuel pc dst p n : Nat} {bs : List UInt8}

/-- A failed parse may change both the cursor and the output.
    Only a successful parse supplies the next suffix and the value. -/
theorem stream_compact {image : List Nat} {base pos : Nat} {caller : Registers}
    (leaf : Link.Leaf image base rsCompactBytes)
    (first : Link.AtPC image domain s fuel base v m)
    (link : v 1 = address pc) (reader : v 10 = caller 10+40) (output : v 11 = dst)
    (mapped : Mapped domain 24 (caller 10+40))
    (view : StreamView domain caller m p n pos bs)
    (room : p+n < 2^64) (top : caller 10+360 ≤ 2^64) (away : dst+8 ≤ caller 10)
    (apart : ∀ i, p+pos ≤ i → i < p+n →
      i < caller 10 ∨ caller 10+360 ≤ i) :
    let a := Compact.after (caller 10+40) dst p n bs m
    ∃ w, Preserved v w ∧ w 10 = (if (VM.readCompact bs).isSome then 1 else 0) ∧
      Link.AtPC image domain s (fuel+80) pc w a ∧
      ∀ x rest, VM.readCompact bs = some (x,rest) →
        readLE a 8 (caller 10+56) = n-rest.length ∧ readLE a 8 dst = x := by
  obtain ⟨t, steps, entry, cover⟩ := first
  have := view.remaining
  have idx : n-bs.length = pos := by omega
  have path := call_compact v (caller 10+40) dst p (n-bs.length) bs
    (by omega) (by omega) (by omega) (by omega)
  rw [call, put_same reader, put_same output] at path
  have memory := Compact.memoryOfSuffix (bs := bs) (n := n) (by omega)
    view.pointer view.size (view.position.trans idx.symm)
    (by rw [idx]; exact view.payload.bytes)
    (fun i lo hi => by have := apart i (by omega) hi; omega) dst
  have loads := compact_mapped (dst := dst) (n := n) (p := p) (bs := bs) mapped
    (by rw [idx]; exact view.payload.mapped) (by omega)
  obtain ⟨w, keep, ok, u, run, done⟩ := leaf.invoke entry cover link path memory loads
  exact ⟨w, keep, ok, ⟨u, steps.append run, done⟩, fun _ _ parsed =>
    Compact.result (rd := caller 10+40) (p := p) m (by omega) (by omega)
      (.inl (by omega)) parsed⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
