import Zstd.Paged.LiteralRun
import Zstd.Paged.HistoryStream

/-! Connect a physical page update to the logical stream. History
    may change the model of unread bytes, but never the prefix, and
    the visitor must see each finished page before it can be reused. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


variable {initial bytes next : RAM} {pages : List Delivery}

theorem Written.history (write : Written w o a z pos n) (space : Region domain w o)
    (p : Piece o pos left n) (hist : o.History a initial bytes pos)
    (same : ∀ i, i < pos → bytes i = next i)
    (data : ∀ i, i < n → z (o.address pos + i) = next (pos + i)) :
    o.History (o.after z pos n) initial next (pos+n) ∧
      o.stream bytes pos ++ deliveries o z pos n = o.stream next (pos+n) := by
  have := p.range
  have := p.live
  have := p.fits
  have := p.size
  have := space.descRecord
  have := space.descBuffer
  have := space.layout.recordBuffer
  have fr := write.fragment space p hist.stored hist.atPos
  have owners : o.Owners z (pos/2048+1) :=
    hist.installed space.layout (by omega) (fun i l b => write i (by omega) (by omega))
  have buffer := hist.buffer.append p.room same (fun i l b out =>
    (write i (by omega) out).trans (o.install_outside _ _ i (by omega))) data
  exact ⟨fr.history owners buffer,fr.stream buffer same⟩

theorem Source.map {step step' fail : RAM → Prop} (src : Source domain u a step fail)
    (carry : ∀ z, step z → step' z) : Source domain u a step' fail := by
  cases src with
  | plain h next => exact .plain h (carry _ next)
  | @coded work lo hi idx width tree ss old q target fits next =>
    refine .coded old q target fits ?_
    intro z same
    have result := next z same
    cases answer : Zstd.LiteralSource.copy old (u 20) ss with
    | none =>
      rw [answer] at result
      exact result
    | some pair =>
      obtain ⟨buf,rest⟩ := pair
      rw [answer] at result
      exact fun data after => carry _ (result data after)

abbrev Input := Nat → Nat → RAM → RAM → Prop

def Tracked (o : Output) (initial : RAM) (prior : List Delivery) (J : Input) : Invariant :=
  fun pos left a pages => ∃ bytes, o.History a initial bytes pos ∧
    prior ++ pages = o.stream bytes pos ∧ J pos left a bytes

def Continue (o : Output) (J : Input) (pos left n : Nat) (bytes z : RAM) :=
  ∃ next, (∀ i, i < pos → bytes i = next i) ∧
    (∀ i, i < n → z (o.address pos + i) = next (pos + i)) ∧
    J (pos+n) (left-n) (o.after z pos n) next

def Supply (domain : Nat → Prop) (o : Output) (w : Registers) (initial : RAM)
    (prior : List Delivery) (J : Input) (failed : Failure) :=
  ∀ {pos left a bytes pages n u}, o.History a initial bytes pos →
    prior ++ pages = o.stream bytes pos → J pos left a bytes →
    Piece o pos left n → Regs w u left → u 11+u 10 = o.address pos → u 20 = n →
    Source domain u (o.install a pos) (Continue o J pos left n bytes) (fun z => failed z pages)

theorem Supply.strategy {prior : List Delivery} {J : Input} {failed : Failure}
    (supply : Supply domain o w initial prior J failed) (space : Region domain w o) :
    Strategy domain o w (Tracked o initial prior J) failed := by
  constructor
  · rintro pos left a pages ⟨bytes,hist,_⟩
    exact ⟨hist.stored,hist.atPos⟩
  rintro pos left a pages n u ⟨bytes,hist,trace,state⟩ piece regs dst count
  apply (supply hist trace state piece regs dst count).map
  rintro z ⟨next,same,data,fresh⟩ write
  obtain ⟨after,events⟩ := write.history space piece hist same data
  exact ⟨next,after,by rw [← List.append_assoc,trace,events],fresh⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
