import RegScript.CSource.Site.Layout.Close
import RegScript.ReleaseSiteIntervals

namespace RegScript.CSource.ReleaseLayout
open Driver Step Native
local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

/-- The layout pass advances on original, borrowed byte spans. Each
REPEAT closure carries its proof of an initialized target ordinal. -/
inductive Trace (d : Directory) (wire : Bytes) (target : UInt32) (ord : Fin 4 → Option UInt8)
    (value : Nat → UInt8) : Scan.State → Layout.Log UInt64 → Scan.State → Layout.Log UInt64 → Prop where
  | done (s l) : Trace d wire target ord value s l s l
  | more {s l mid last out} (move : (ReleaseScan.grammar d false).step wire s = .inr mid)
      (known : Readable target ord value s l)
      (rest : Trace d wire target ord value mid
        (observe d wire target.toNat (fun i => (value i).toNat) s l) last out) :
      Trace d wire target ord value s l last out

theorem Trace.append {d wire target ord val s l m mid z out}
    (first : Trace d wire target ord val s l m mid) (last : Trace d wire target ord val m mid z out) :
    Trace d wire target ord val s l z out := by
  induction first with
  | done => exact last
  | more step safe path ih => exact .more step safe (ih last)

theorem Readable.at_header (s : Scan.State) (inside : s.pc ≠ s.limit)
    (target : UInt32) (ord : Fin 4 → Option UInt8) (value : Nat → UInt8) (l : Layout.Log α) :
    Readable target ord value s l := by intro f fs r rs j eq; contradiction

/-- Realize every transition through the actual C dispatch and both
arrays of borrowed slots. On the final transition walk returns COMPLETE. -/
theorem Trace.finish {d wire target ord value s l out} {endPC : Nat}
    (path : Trace d wire target ord value s l ⟨endPC,endPC,[]⟩ out) {c : Step.State μ}
    (rep : Rep target ord c s l) (valid : Scan.Valid wire.length s) (size : wire.length ≤ 4000000)
    (fallback : Step.State μ → Status × Step.State μ) :
    ∃ u, Driver.Runs ⟨true,.more,.outcome⟩
      (fun z => (step d wire z).getD (fallback z)) c (.complete,u) ∧
      Rep target ord u ⟨endPC,endPC,[]⟩ out ∧ u.payload = c.payload := by
  generalize final : (⟨endPC,endPC,[]⟩ : Scan.State) = endState at path
  induction path generalizing c with
  | done =>
    cases final
    have donePC : c.pos = c.limit := UInt64.toNat_inj.mp (rep.reader.pos.trans rep.reader.limit.symm)
    have empty : c.depth = 0 := UInt32.toNat_inj.mp rep.reader.depth
    refine ⟨c,.stop ?_ rfl,rep,rfl⟩
    simp [step,Step.call_complete _ _ _ donePC empty]
  | @more ss ll mid last out move safe rest ih =>
    have concrete : ∃ u, step d wire c = some (.more,u) ∧ u.payload = c.payload ∧
        Rep target ord u mid (observe d wire target.toNat (fun i => (value i).toNat) ss ll) := by
      by_cases atEnd : c.pos = c.limit
      · exact step_end d rep valid atEnd move value safe
      · exact step_inside d rep valid size atEnd move (fun i => (value i).toNat)
    obtain ⟨u,ran,payload,state⟩ := concrete
    obtain ⟨v,finish,rep',val⟩ := ih state ((ReleaseScan.grammar d false).valid_next valid move) final
    refine ⟨v,.again (tag := .more) ?_ rfl finish,rep',val.trans payload⟩
    simp [ran]

end RegScript.CSource.ReleaseLayout
