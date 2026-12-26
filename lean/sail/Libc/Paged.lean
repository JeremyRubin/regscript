import Libc.Execute
import Zstd.Huffman.FinishState
import Zstd.Paged.ABI

/-! The Zstd calls have no allocation imports. Concatenate the verifier
and memory-library traces through return, interrupting only for visitors.
Delivery bytes are captured before a later write can reuse the slot. -/
namespace RegScript.RV64.SailProof.Libc

open Verifier ZstdOp ZstdOp.Paged
open WordEncoding (Byte)

noncomputable section

variable {domain : Nat → Prop} {v w : Registers} {s u : Cpu} {m : RAM}
  {pc fuel : Nat} {α : Type} {answer : Option α}

/-- A single execution from entry to the caller, with the required
success flag. On failure, the output may have been partially written. -/
def Finished (domain : Nat → Prop) (v : Registers) (pc : Nat) (answer : Option α)
    (writes : α → RAM → Prop) (s : Cpu) : Prop :=
  ∃ k r z, Preserved v r ∧ r 10 = answer.isSome.toNat ∧
    (∀ value, answer = some value → writes value z) ∧ Link.AtPC linked domain s k pc r z

private theorem before (initial : s = u ∨ ∃ n, Link.Runs linked n s u)
    (last : Link.AtPC linked domain u fuel pc w m) :
    ∃ n, Link.AtPC linked domain s n pc w m := by
  rcases initial with rfl | ⟨n, steps⟩
  · exact ⟨_, last⟩
  obtain ⟨back, remaining, done⟩ := last
  exact ⟨_, back, steps.append remaining, done⟩

private theorem Finished.prepend {writes : α → RAM → Prop}
    (last : Finished domain v pc answer writes u)
    (initial : s = u ∨ ∃ n, Link.Runs linked n s u) :
    Finished domain v pc answer writes s := by
  obtain ⟨_, r, z, kept, flag, output, done⟩ := last
  obtain ⟨n, run⟩ := before initial done
  exact ⟨n, r, z, kept, flag, output, run⟩

def residentBytes (v : Registers) (out : Array UInt8) (z : RAM) : Prop :=
  out.size = v 14 ∧ ∀ i, i < out.size → out[i]? = some (z (v 13 + i))

def lastUses (v : Registers) (values : List Nat) (z : RAM) : Prop :=
  values = (List.range (pages (v 14))).map (fun i => readLE z 2 (v 15 + 2 * i))

def delivered (v : Registers) (m : RAM) (body : List Byte) (ds : List Delivery)
    (bytes : List UInt8) (z : RAM) : Prop :=
  bytes.length = v 14 ∧ ds = (if v 15 = 0 then [] else pageSlices bytes) ∧
  ∃ p, Zstd.Native.readPrefix body = some p ∧ ∀ i, i < 131072 →
    z (v 13 + i) = Zstd.Physical.replay (Zstd.pageSlot Zstd.bitRead (Decode.pack p.tape))
      (Decode.seedBytes v m) (Zstd.memory bytes.toArray) bytes.length i

/-- Only a call to the supplied visitor beyond the linked image can
interrupt execution. With the visitor disabled there is one uninterrupted
run, even if the decoder fails. -/
inductive PageRuns (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (answer : Option (List UInt8)) :
    (List Delivery → List UInt8 → RAM → Prop) → Cpu → Prop where
  | done {post s} : Finished domain v pc answer (post []) s → PageRuns domain v pc answer post s
  | call {post s fuel target ret w m} : Link.AtPC linked domain s fuel target w m →
      PageCall domain (v 15) (v 16) w target ret →
      origin + linked.length ≤ address target →
      (∀ back t, Ready back t (ptr ret) → Covers back m domain → Restores w t →
        PageRuns domain v pc answer (fun ds => post (snapshot m w :: ds)) back) →
      PageRuns domain v pc answer post s

variable {result : Option (List UInt8)} {post : List Delivery → List UInt8 → RAM → Prop}

/-- Every visitor invocation admits a return preserving the decoder's RAM.
The continuation therefore implies an actual final run. -/
theorem PageRuns.nonempty (run : PageRuns domain v pc result post s) :
    ∃ t ds, Finished domain v pc result (post ds) t := by
  induction run with
  | done h => exact ⟨_, [], h⟩
  | @call _ _ _ _ _ w m reached visitor _ _ ih =>
    obtain ⟨back, t, ready, ram, kept, _⟩ := reached.hostReturn m (by decide : 0 < 2^64)
    rw [visitor.link] at ready
    obtain ⟨final, ds, h⟩ := ih back t ready ram kept
    exact ⟨final, snapshot m w :: ds, h⟩

theorem PageRuns.disabled (run : PageRuns domain v pc result post s) (null : v 15 = 0) :
    Finished domain v pc result (post []) s := by
  cases run with
  | done h => exact h
  | call _ visitor _ _ =>
    have := visitor.handler
    unfold address origin at this
    omega

private theorem PageRuns.prepend (run : PageRuns domain v pc result post u)
    (initial : s = u ∨ ∃ n, Link.Runs linked n s u) :
    PageRuns domain v pc result post s := by
  cases run with
  | done h => exact .done (h.prepend initial)
  | call reached visitor outside next =>
    obtain ⟨_, lead⟩ := before initial reached
    exact .call lead visitor outside next

theorem resident {result : Option (Array UInt8)}
    (trace : Link.ThroughMemory text domain (residentResult domain v pc result) s) :
    Finished domain v pc result (residentBytes v) s := by
  obtain ⟨u, initial, done⟩ := memory trace
  refine Finished.prepend ?_ initial
  cases result with
  | none =>
    obtain ⟨_, r, z, keep, flag, last⟩ := done
    exact ⟨_, r, z, keep, flag, (fun _ h => nomatch h), hit last⟩
  | some bytes =>
    obtain ⟨_, r, z, keep, flag, length, output, last⟩ := done
    exact ⟨_, r, z, keep, flag, fun _ h => by cases h; exact ⟨length, output⟩, hit last⟩

theorem planner {result : Option (List Nat)}
    (trace : Link.ThroughMemory text domain (PlanResult domain v pc result) s) :
    Finished domain v pc result (lastUses v) s := by
  obtain ⟨u, initial, done⟩ := memory trace
  refine Finished.prepend ?_ initial
  cases result with
  | none =>
    obtain ⟨z, _, r, keep, flag, last⟩ := done
    exact ⟨_, r, z, keep, flag, (fun _ h => nomatch h), hit last⟩
  | some values =>
    obtain ⟨z, ⟨_, r, keep, flag, last⟩, output⟩ := done
    exact ⟨_, r, z, keep, flag, fun _ h => by cases h; exact output, hit last⟩

private theorem pageRuns {original : Cpu → List Delivery → Prop}
    (external : v 15 ≠ 0 → origin + linked.length ≤ v 15)
    (trace : ThroughPages domain (v 15) (v 16) original s)
    (finish : ∀ t ds, original t ds → Finished domain v pc result (post ds) t) :
    PageRuns domain v pc result post s := by
  induction trace generalizing post with
  | done h => exact .done (finish _ [] h)
  | memory path _ ih =>
    obtain ⟨u, initial, done⟩ := memory path
    exact (ih u done finish).prepend initial
  | call reached visitor _ ih =>
    refine .call (hit reached) visitor ?_ ?_
    · rw [← visitor.handler]
      apply external
      rw [visitor.handler]
      unfold address origin
      omega
    intro back t ready ram kept
    exact ih back t ready ram kept (fun t ds h => finish t _ h)

theorem paged {body : List Byte}
    (external : v 15 ≠ 0 → origin + linked.length ≤ v 15)
    (trace : ThroughPages domain (v 15) (v 16) (VisitResult domain v m pc body result) s) :
    PageRuns domain v pc result (delivered v m body) s := by
  apply pageRuns external trace
  intro t ds done
  cases result with
  | none =>
    obtain ⟨z, _, r, keep, flag, last⟩ := done
    exact ⟨_, r, z, keep, flag, (fun _ h => nomatch h), hit last⟩
  | some bytes =>
    obtain ⟨z, ⟨_, r, keep, flag, last⟩, output⟩ := done
    exact ⟨_, r, z, keep, flag, fun _ h => by cases h; exact output, hit last⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Libc
