import ExecShaExpand

/-! The eight live chaining words and the six words spilled across the mixing loop. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}

structure Stored (m : RAM) (ctx : Nat) (st : Words) : Prop where
  a : readLE m 4 (ctx) = st.a.toNat
  b : readLE m 4 (ctx+4) = st.b.toNat
  c : readLE m 4 (ctx+8) = st.c.toNat
  d : readLE m 4 (ctx+12) = st.d.toNat
  e : readLE m 4 (ctx+16) = st.e.toNat
  f : readLE m 4 (ctx+20) = st.f.toNat
  g : readLE m 4 (ctx+24) = st.g.toNat
  h : readLE m 4 (ctx+28) = st.h.toNat

theorem Stored.keep (stored : Stored m ctx initial)
    (same : ∀ i, ctx ≤ i → i < ctx+32 → a i = m i) : Stored a ctx initial := by
  constructor
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.a
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.b
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.c
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.d
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.e
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.f
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.g
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans stored.h

def writeState (m : RAM) (ctx : Nat) (st : Words) :=
  let m := storeLE m 4 (ctx) (st.a.toNat)
  let m := storeLE m 4 (ctx+4) (st.b.toNat)
  let m := storeLE m 4 (ctx+8) (st.c.toNat)
  let m := storeLE m 4 (ctx+12) (st.d.toNat)
  let m := storeLE m 4 (ctx+16) (st.e.toNat)
  let m := storeLE m 4 (ctx+20) (st.f.toNat)
  let m := storeLE m 4 (ctx+24) (st.g.toNat)
  let m := storeLE m 4 (ctx+28) (st.h.toNat)
  m

theorem writeState.get (m : RAM) (ctx : Nat) (st : Words) :
    Stored (writeState m ctx st) ctx st := by
  unfold writeState
  constructor
  · iterate 7 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 6 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 5 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 4 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 3 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · iterate 1 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  · exact read_store _ _ _ _ (UInt32.toNat_lt _)

theorem writeState.keep (m : RAM) (ctx : Nat) (st : Words)
    (away : i < ctx ∨ ctx+32 ≤ i) : writeState m ctx st i = m i := by
  unfold writeState
  iterate 8 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

structure Spilled (m : RAM) (sp : Nat) (st : Words) : Prop where
  h : readLE m 8 (sp+56) = rv.signed 32 st.h.toNat
  g : readLE m 8 (sp+48) = rv.signed 32 st.g.toNat
  f : readLE m 8 (sp+40) = rv.signed 32 st.f.toNat
  e : readLE m 8 (sp+32) = rv.signed 32 st.e.toNat
  d : readLE m 8 (sp+24) = rv.signed 32 st.d.toNat
  c : readLE m 8 (sp+16) = rv.signed 32 st.c.toNat

def spill (m : RAM) (sp : Nat) (st : Words) :=
  let m := storeLE m 8 (sp+56) (rv.signed 32 st.h.toNat)
  let m := storeLE m 8 (sp+48) (rv.signed 32 st.g.toNat)
  let m := storeLE m 8 (sp+40) (rv.signed 32 st.f.toNat)
  let m := storeLE m 8 (sp+32) (rv.signed 32 st.e.toNat)
  let m := storeLE m 8 (sp+24) (rv.signed 32 st.d.toNat)
  let m := storeLE m 8 (sp+16) (rv.signed 32 st.c.toNat)
  m

private theorem fits (x : UInt32) : rv.signed 32 x.toNat < 256^8 := by
  have := x.toNat_lt
  change sx 32 x.toNat < _
  unfold sx
  split <;> omega

theorem spill.get (m : RAM) (sp : Nat) (st : Words) :
    Spilled (spill m sp st) sp st := by
  unfold spill
  constructor
  · iterate 5 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits _)
  · iterate 4 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits _)
  · iterate 3 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits _)
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits _)
  · iterate 1 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (fits _)
  · exact read_store _ _ _ _ (fits _)

theorem spill.keep (m : RAM) (sp : Nat) (st : Words)
    (away : i < sp+16 ∨ sp+64 ≤ i) : spill m sp st i = m i := by
  unfold spill
  iterate 6 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem table_spill (table : Table m sp ws 64) (st : Words) : Table (spill m sp st) sp ws 64 :=
  fun _ h => (read_same _ _ (fun _ lo hi => spill.keep _ _ _ (by omega))).trans (table _ h)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
