import VerifierFetch
import Zstd.Huffman.HistogramClear
import Zstd.Huffman.HistogramIncrement
import Zstd.Huffman.HistogramTest
import Zstd.Huffman.HistogramVerifier

/-! Both weight encodings use the same loop. A successful return
    to the log computation carries all twelve counts and the exact
    sum. Every rejection preserves memory outside the histogram. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace Histogram

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {t r : Registers} {m a : RAM}
  {start fuel : Nat} {ws done rest : List Nat}

theorem Code.loop (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (h : Input domain t m ws) (eq : ws = done ++ rest)
    (state : State t r done rest.length) (bins : Bins t m a done)
    (hit : Link.AtPC text domain s fuel (if rest.length ≠ 0 then start+320 else start+336) r a) :
    Result text domain s start t m ws := by
  induction rest generalizing done r a fuel with
  | nil =>
    rw [List.append_nil] at eq
    subst ws
    exact code.finish image hit h.small state bins
  | cons x rest ih =>
    have go := code.readWeight image hit h eq state bins
    by_cases bad : 11 < x
    · rw [if_pos bad] at go
      refine ⟨fuel+2,_,_,state.loaded.toBase,bins.outside,?_⟩
      rw [if_neg (by
        intro ok
        have good := ok.1
        simp only [eq,List.all_append,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at good
        omega)]
      exact go
    rw [if_neg bad] at go
    have located := go.then_tail image (by decide) (code.slot rv _)
    have good := Nat.le_of_not_lt bad
    have indexed := state.loaded.indexed h.top good rfl
    obtain ⟨u,b,fixed,next,step⟩ := code.increment image located h eq indexed bins good
    exact ih (by rw [eq,List.append_assoc]; rfl) fixed next step

theorem Code.run (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+309) t a)
    (h : Input domain t m ws) (bins : Bins t m a []) :
    Result text domain s start t m ws := by
  have go := hit.then_tail image (by decide) (code.enter rv t)
  apply code.loop image h (List.nil_append ws).symm h.setupState bins
  rw [if_pos (Nat.ne_of_gt h.positive)]
  exact go

end Histogram

variable {domain : Nat → Prop} {s : Cpu} {t : Registers} {m : RAM}
  {fuel : Nat} {ws : List Nat}

theorem zstdHistogram (hit : Link.AtPC text domain s fuel (ZstdPC.block+303) t m)
    (h : Histogram.Input domain t m ws) :
    Histogram.Result text domain s ZstdPC.block t m ws :=
  zstd_huffman_histogram.run verifier_image
    (zstd_huffman_histogram.clearBins verifier_image hit h.top) h (Histogram.cleared.read t m)

theorem zstdHistogramCleared (hit : Link.AtPC text domain s fuel (ZstdPC.block+309) t m)
    (h : Histogram.Input domain t m ws)
    (cleared : ∀ x, x ≤ 11 → readLE m 4 (Histogram.slot t x) = 0) :
    Histogram.Result text domain s ZstdPC.block t m ws :=
  zstd_huffman_histogram.run verifier_image hit h
    ⟨fun x hx => by simpa only [List.count_nil] using cleared x hx,fun _ _ => rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
