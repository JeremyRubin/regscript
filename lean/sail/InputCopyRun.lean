import InputCopy

/-! Execute the receipt copy. Signed loads followed by four-byte
  stores preserve the fields even when their top bits are set. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

private theorem low (m : RAM) (p : Nat) :
    rv.low (rv.signed 32 (readLE m 4 p)) = readLE m 4 p := by
  have bound : readLE m 4 p < 2^32 := read_fits m 4 p
  change sx 32 (readLE m 4 p) % 2^32 = _
  unfold sx
  split <;> omega

theorem CopyCode.run (code : CopyCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+293) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (dest : readLE m 8 (base+16) = out)
    (fits : out+20 ≤ 2^64) (apart : out+20 ≤ base ∨ base+496 ≤ out) :
    ∃ t, Fixed base caller t ∧ t 17 = 1 ∧
      Link.AtPC text domain s (fuel+13) (start+262) t (copyResult m base out) := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 96) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have dst (n : Nat) (small : n ≤ 16) : rv.plus out n = out+n :=
    Nat.mod_eq_of_lt (by omega)
  have field (n : Nat) (small : n ≤ 96) : Mapped domain 4 (base+n) :=
    fun k lo hi => stack.mapped k (by omega) (by omega)
  have keep (n : Nat) (small : n ≤ 92) :
      readLE (storeLE m 4 (out+16) (readLE m 4 (base+96))) 4 (base+n) = readLE m 4 (base+n) :=
    read_same _ _ fun k lo hi => store_outside _ _ _ _ _ (by omega)
  refine ⟨_, fixed.copied out (readLE m 4 (base+96)) (readLE m 4 (base+80))
    (readLE m 4 (base+84)) (readLE m 4 (base+88)) (readLE m 4 (base+92)), rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code rv w, fixed.sp, addr 96 (by decide), addr 16 (by decide), addr 80 (by decide),
    addr 84 (by decide), addr 88 (by decide), addr 92 (by decide)]
  refine Link.Reaches.load (field 96 (by decide)) rfl ?_
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega)) dest ?_
  rw [dst 16 (by decide), dst 0 (by decide), dst 4 (by decide), dst 8 (by decide), dst 12 (by decide)]
  refine Link.Reaches.store (low ..) ?_
  refine Link.Reaches.load (field 80 (by decide)) (keep 80 (by decide)) ?_
  refine Link.Reaches.load (field 84 (by decide)) (keep 84 (by decide)) ?_
  refine Link.Reaches.load (field 88 (by decide)) (keep 88 (by decide)) ?_
  refine Link.Reaches.load (field 92 (by decide)) (keep 92 (by decide)) ?_
  iterate 4 refine Link.Reaches.store (low ..) ?_
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
