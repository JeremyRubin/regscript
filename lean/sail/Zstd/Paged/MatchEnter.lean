import Zstd.Paged.MatchFrame

/-! Reject a zero distance, a distance beyond the P2 window or a
    reference before the start. Zero-length matches enter no page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start : Nat}

def Started (text : List Nat) (domain : Nat → Prop) (s : Cpu) (start : Nat)
    (w : Registers) (m : RAM) (o : Output) (pos : Nat) :=
  if 0 < w 11 ∧ w 11 ≤ 16384 ∧ w 11 ≤ pos ∧ w 12 ≠ 0 then
    ∃ k t, Active w t o (w 11) (w 12) ∧ Link.AtPC text domain s k (start+40) t (saved w m)
  else
    ∃ k t, Fixed w t ∧ t 19 = (if 0 < w 11 ∧ w 11 ≤ 16384 ∧ w 11 ≤ pos then 1 else 0) ∧
      Link.AtPC text domain s k (start+207) t (saved w m)

theorem FrameCode.beginMatch (code : FrameCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (h : Frame domain w) (layout : o.Layout domain) (ptr : w 10 = o.ptr)
    (bound : pos ≤ o.size) (read : readLE (saved w m) 4 (o.ptr+8) = pos) :
    Started text domain s start w m o pos := by
  have := h.top
  have := h.fits 2
  let a := put w 2 (sp w)
  have enter : Link.AtPC text domain s (fuel+15)
      (if w 11 = 0 then start+204 else start+15) a (saved w m) := by
    apply hit.then_segment image (by decide)
    rw [code.enter,show rv.plus (w 2) (2^64-112) = sp w by
      change (w 2+(2^64-112))%2^64 = _
      omega]
    apply Link.Reaches.save (size := 112) (by omega) Frame.inside
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold Started
  by_cases zero : w 11 = 0
  · rw [if_pos zero] at enter
    rw [if_neg (by omega),if_neg (by omega)]
    refine ⟨_,_,⟨rfl,?_⟩,rfl,enter.then_tail image (by decide) (code.zero _ _)⟩
    intro i q ne free
    simp [slots] at free
    simp only [a,put,ne,free,↓reduceIte]
  rw [if_neg zero] at enter
  let b := checkRegs rv a
  have limit : Link.AtPC text domain s (fuel+20)
      (if 16384 < w 11 then start+207 else start+20) b (saved w m) := by
    apply enter.then_segment image (k := 5) (by decide)
    rw [code.limit,show a 11 = w 11 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have fixed : Fixed w b := by
    refine ⟨rfl,?_⟩
    intro i q ne free
    have neq : i ≠ 10 := by simp [volatile] at q; omega
    simp [slots] at free
    simp only [a,b,checkRegs,put,ne,neq,free,↓reduceIte]
  by_cases far : 16384 < w 11
  · rw [if_pos far] at limit
    rw [if_neg (by omega),if_neg (by omega)]
    exact ⟨_,b,fixed,rfl,limit⟩
  rw [if_neg far] at limit
  have := layout.recordTop
  have := layout.limit
  have out : b 18 = o.ptr := (Nat.mod_eq_of_lt (h.fits 10)).trans ptr
  have distance : b 9 = w 11 := Nat.mod_eq_of_lt (h.fits 11)
  let c := put b 10 pos
  have prior : Link.AtPC text domain s (fuel+22)
      (if pos < w 11 then start+207 else start+22) c (saved w m) := by
    apply limit.then_segment image (k := 2) (by decide)
    rw [code.prior,out,show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i l r => layout.record i (by omega) (by omega)) read ?_
    dsimp only
    rw [show rv.signed 32 pos = pos from if_pos (by omega),distance,show put b 10 pos 10 = pos from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have same : Fixed w c := by
    refine ⟨fixed.stack,?_⟩
    intro i q ne free
    rw [show c i = b i from if_neg (by simp [volatile] at q; omega),fixed.other i q ne free]
  by_cases short : pos < w 11
  · rw [if_pos short] at prior
    rw [if_neg (by omega),if_neg (by omega)]
    exact ⟨_,c,same,rfl,prior⟩
  rw [if_neg short] at prior
  let d := put c 26 (w 12)
  have length : Link.AtPC text domain s (fuel+24)
      (if w 12 = 0 then start+206 else start+24) d (saved w m) := by
    apply prior.then_segment image (k := 2) (by decide)
    rw [code.length,show c 12 = w 12 from rfl,
      show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (h.fits 12)]
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases empty : w 12 = 0
  · rw [if_pos empty] at length
    rw [if_neg (by omega),if_pos (by omega)]
    refine ⟨_,put d 19 1,⟨same.stack,?_⟩,rfl,length.then_tail image (k := 1) (by decide) (code.empty _ _)⟩
    intro i q ne free
    have old := same.other i q ne free
    simp [slots] at free
    simp only [d,put,free,↓reduceIte,old]
  rw [if_neg empty] at length
  rw [if_pos (by omega)]
  refine ⟨_,beginRegs rv d,⟨⟨same.stack,?_⟩,distance,out,rfl,rfl,rfl,rfl⟩,
    length.then_tail image (k := 5) (by decide) (code.beginRun _ _)⟩
  intro i q ne free
  have old := same.other i q ne free
  simp [slots] at free
  simp only [d,beginRegs,put,free,↓reduceIte,old]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
