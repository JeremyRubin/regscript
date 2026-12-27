import VerifierPreflight
import WalkArenaAllocation
import InputAuth
import Link.ServiceCall

/-! Concrete runs between the public entry and its caller. Each host
  boundary is preceded by a nonempty linked Sail run. The host resumes
  at the saved link with the stated effects on mapped RAM. For existence
  we can choose a free that leaves released bytes unchanged. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier WalkBatch.Preflight

/-- A trace fixes the available service callbacks once. With no services
    installed, only the verifier's existing memory, allocation and
    authentication calls can appear in the trace. -/
inductive Reply (domain : Nat → Prop) (callback : Nat) (ok : Bool) (owner : Nat)
    (w u : Registers) (m : RAM) :
    Option Link.Services → Nat → RAM → Prop where
  | auth {svc} : w 1 = address (inputBase+140) → u 10 = ok.toNat →
      Reply domain callback ok owner w u m svc callback m
  | copy {svc pc} : Link.CopyCall domain w pc → u 10 = w 10 →
      Reply domain callback ok owner w u m svc 49152 (Link.moveBytes m (w 10) (w 11) (w 12))
  | fill {svc pc} : Link.FillCall domain w pc → u 10 = w 10 →
      Reply domain callback ok owner w u m svc 49153 (Link.fillBytes m (w 10) (w 11) (w 12))
  | move {svc pc} : Link.MoveCall domain w pc → u 10 = w 10 →
      Reply domain callback ok owner w u m svc 49154 (Link.moveBytes m (w 10) (w 11) (w 12))
  | compare {svc pc} : Link.CompareCall domain w pc → Link.CompareResult m w u →
      Reply domain callback ok owner w u m svc 49155 m
  | allocate {svc zero n contents} : ArenaRequest w routineScanSite n zero → u 10 = owner →
      owner ≠ 0 → owner+n < 2^64 → Mapped domain n owner →
      Reply domain callback ok owner w u m svc (allocPC zero)
        (allocationRAM m zero owner n contents)
  | free {svc} : w 1 = address (routineScanSite+266) → (w 10 = 0 ∨ w 10 = owner) →
      Reply domain callback ok owner w u m svc 49159 m
  | service {h pc target status change a} :
      Link.ServiceCall h domain w m pc target status change → u 10 = status.toNat →
      change a → Reply domain callback ok owner w u m (some h) target a

inductive Execution (domain : Nat → Prop) (callback : Nat) (ok : Bool) (owner : Nat)
    (svc : Option Link.Services) : Cpu → Cpu → Prop where
  | done {s t fuel} : Link.Runs text fuel s t → Execution domain callback ok owner svc s t
  | call {s back t fuel pc w u m a} :
      Link.AtPC text domain s fuel pc w m → Reply domain callback ok owner w u m svc pc a →
      Ready back u (BitVec.ofNat 64 (w 1)) → Covers back a domain → Restores w u →
      Execution domain callback ok owner svc back t →
      Execution domain callback ok owner svc s t

variable {domain : Nat → Prop} {s t back : Cpu} {m a : RAM} {w u : Registers}
  {callback owner fuel pc : Nat} {ok : Bool} {svc : Option Link.Services}
  {post goal : Cpu → Prop}

theorem Execution.prepend (start : Link.Runs text fuel s back)
    (tail : Execution domain callback ok owner svc back t) :
    Execution domain callback ok owner svc s t := by
  cases tail with
  | done run => exact .done (start.append run)
  | call hit reply ready data kept more =>
    obtain ⟨cpu, run, atCall, ram⟩ := hit
    exact .call ⟨cpu, start.append run, atCall, ram⟩ reply ready data kept more

def Delivers (domain : Nat → Prop) (callback : Nat) (ok : Bool) (owner : Nat)
    (svc : Option Link.Services) (s : Cpu) (goal : Cpu → Prop) :=
  ∃ t, Execution domain callback ok owner svc s t ∧ goal t

theorem Delivers.call (hit : Link.AtPC text domain s fuel pc w m)
    (reply : Reply domain callback ok owner w u m svc pc a)
    (ready : Ready back u (BitVec.ofNat 64 (w 1))) (data : Covers back a domain)
    (saved : Restores w u) (tail : Delivers domain callback ok owner svc back goal) :
    Delivers domain callback ok owner svc s goal := by
  obtain ⟨t, run, done⟩ := tail
  exact ⟨t, .call hit reply ready data saved run, done⟩

theorem Delivers.fills (run : Link.ThroughFills text domain post s)
    (resume : ∀ cpu, post cpu → Delivers domain callback ok owner svc cpu goal) :
    Delivers domain callback ok owner svc s goal := by
  induction run with
  | done h => exact resume _ h
  | call hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    apply Delivers.call hit (.fill valid rfl) ready covered (.refl _)
    rw [valid.link] at ready
    exact ih back _ ready covered (.refl _)

theorem Delivers.memory (run : Link.ThroughMemory text domain post s)
    (resume : ∀ cpu, post cpu → Delivers domain callback ok owner svc cpu goal) :
    Delivers domain callback ok owner svc s goal := by
  induction run with
  | done h => exact resume _ h
  | copy hit valid _ ih =>
    obtain ⟨back, t, ready, covered, same, result⟩ := valid.resume hit
    apply Delivers.call hit (.copy valid result) ready covered same
    rw [valid.link] at ready
    exact ih back t ready covered same
  | fill hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    apply Delivers.call hit (.fill valid rfl) ready covered (.refl _)
    rw [valid.link] at ready
    exact ih back _ ready covered (.refl _)
  | move hit valid _ ih =>
    obtain ⟨back, ready, covered⟩ := valid.resume hit
    apply Delivers.call hit (.move valid rfl) ready covered (.refl _)
    rw [valid.link] at ready
    exact ih back _ ready covered (.refl _)
  | compare hit valid _ ih =>
    obtain ⟨back, t, ready, covered, same, result⟩ := valid.resume hit
    have next := ih back t ready covered same result
    refine Delivers.call hit (.compare valid result) ?_ covered same next
    rw [valid.link]
    exact ready

theorem Delivers.services {h : Link.Services} (run : Link.ThroughServices text domain h post s)
    (resume : ∀ cpu, post cpu → Delivers domain callback ok owner (some h) cpu goal) :
    Delivers domain callback ok owner (some h) s goal := by
  induction run with
  | done live => exact resume _ live
  | memory path _ ih => exact Delivers.memory path ih
  | call hit req _ ih =>
    obtain ⟨back, t, a, ready, data, abi, bit, legal⟩ := req.resume hit
    have next := ih back t a ready data abi bit legal
    refine Delivers.call hit (.service req bit legal) ?_ data abi next
    rw [req.link]
    exact ready

theorem Delivers.auth {user wire size : Nat} {after : Bool → Cpu → Prop}
    (run : ThroughAuth text domain s a w inputBase callback user wire size after)
    (resume : ∀ cpu, after ok cpu → Delivers domain callback ok owner svc cpu goal) :
    Delivers domain callback ok owner svc s goal := by
  obtain ⟨_, _, hit, request, cont⟩ := run
  obtain ⟨back, t, ready, data, abi, answer⟩ :=
    hit.hostReturn a (p := ok.toNat) (by cases ok <;> decide)
  apply Delivers.call hit (.auth request.link answer) ready data abi
  rw [request.link] at ready
  exact resume back (cont ok back t ready data abi answer)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
