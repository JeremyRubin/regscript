import ExecShaStored

/-! Load the chaining state and preserve a copy for feed-forward across all 64 rounds. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}

theorem Space.stackAddr (frame : Space domain sp ctx) {n : Nat} (ok : n ≤ 432) :
    rv.plus sp n = sp+n := by
  have := frame.above
  have := frame.room
  exact Nat.mod_eq_of_lt (by omega)

theorem Space.ctxAddr (frame : Space domain sp ctx) {n : Nat} (ok : n ≤ 104) :
    rv.plus ctx n = ctx+n := by
  have := frame.room
  exact Nat.mod_eq_of_lt (by omega)

theorem constantsKeep (ro : Constants domain m) {p : Nat} (below : 0x1bbc0 ≤ p)
    (same : ∀ i, i < p → a i = m i) : Constants domain a :=
  ⟨ro.words, fun j h => (read_same _ _ (fun k lo hi => same k (by omega))).trans (ro.table j h),
    ro.pad.keep (fun k lo hi => same k (by simp only [List.length_cons,List.length_replicate] at hi; omega))⟩

def startRegs (op : Alu) (w : Registers) (st : Words) :=
  stateRegs op w st.a.toNat st.b.toNat st.c.toNat st.d.toNat
    st.e.toNat st.f.toNat st.g.toNat st.h.toNat

private theorem start_kept (op : Alu) (w : Registers) (st : Words) :
    Kept w (startRegs op w st) := by
  unfold startRegs stateRegs
  iterate 13 refine Kept.put ?_ _ _ (by decide)
  exact Kept.refl _

private theorem start_fields (op : Alu) (w : Registers) (st : Words) :
    let t := startRegs op w st
    t 6 = op.plus (w 2) 72 ∧ t 7 = op.plus 0x1c000 (2^64-1408) ∧
    t 11 = op.signed 32 st.b.toNat ∧ t 21 = op.signed 32 st.a.toNat ∧
    t 5 = op.plus (t 21) 0 ∧ t 20 = op.plus (t 11) 0 ∧
    t 16 = op.signed 32 st.c.toNat ∧ t 30 = op.signed 32 st.d.toNat ∧
    t 14 = op.signed 32 st.e.toNat ∧ t 13 = op.signed 32 st.f.toNat ∧
    t 12 = op.signed 32 st.g.toNat ∧ t 31 = op.signed 32 st.h.toNat :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem start_words (w : Registers) (st : Words) :
    lanes (startRegs rv w st) = st := by
  obtain ⟨_, _, b, a, aa, bb, c, d, e, f, g, h⟩ := start_fields rv w st
  rw [lanes, aa, bb, a, b, c, d, e, f, g, h]
  simp only [word.plus, word.zero, UInt32.add_zero, word.signed, word.ofWord]

theorem Code.mixAll (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+91) w m) (frame : Space domain sp ctx)
    (constants : Constants domain m) (table : Table m sp ws 64)
    (stateIn : Stored m ctx initial) (stack : w 2 = sp) (context : w 18 = ctx)
    (stop : w 23 = sp+328) :
    ∃ n t, Kept w t ∧ t 11 = rv.signed 32 initial.b.toNat ∧
      t 21 = rv.signed 32 initial.a.toNat ∧ lastLanes t = roundState initial ws 64 ∧
      Link.AtPC text domain s n (start+163) t (spill m sp initial) := by
  let u := startRegs rv w initial
  have next : Link.AtPC text domain s (fuel+19) (start+110) u (spill m sp initial) := by
    apply hit.then_segment image (by decide)
    rw [code.state, stack, context]
    simp (disch := decide) only [frame.stackAddr, frame.ctxAddr]
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.a ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.b ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.c ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.d ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.e ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.f ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.g ?_
    refine Link.Reaches.load (fun j lo hi => frame.state j (by omega) (by omega)) stateIn.h ?_
    iterate 6 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨ptr, key, b, a, _⟩ := start_fields rv w initial
  have keep : Kept w u := start_kept _ _ _
  have ro := constantsKeep constants frame.below (a := spill m sp initial)
    (fun j low => spill.keep _ _ _ (by omega))
  rw [stack, frame.stackAddr (by decide)] at ptr
  have key' : u 7 = 0x1ba80+4*0 := key
  obtain ⟨n, t, saved, b', a', result, exit⟩ := code.rounds image next frame ro
    (table_spill table initial) (show 0 < 64 by decide) ptr
    ((keep 23 (by decide)).trans stop) key' (start_words w initial)
  exact ⟨n,t,keep.trans saved,b'.trans b,a'.trans a,result,exit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
