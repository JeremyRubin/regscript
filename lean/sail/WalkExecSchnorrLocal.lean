import WalkExecSchnorrCode

/-! The local three-byte reader is disjoint from the real program
reader and from the walker's stack spills. -/
namespace RegScript.RV64.SailProof.WalkBatch.ShortSignature

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte fuel policy sp : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : Bytes} {x y : UInt8}

theorem localReader.keep {i : Nat} (away : i < sp+16 ∨ sp+48 ≤ i) :
    localReader a sp x y i = a i := by
  unfold localReader
  iterate 6 rw [store_outside _ _ _ _ _ (by omega)]

theorem localReader.input (room : sp+112 < 2^64) :
    OperandReader (sp+24) (sp+16) 3 (localReader a sp x y) [x%16,y/16,y%16] := by
  refine ⟨by omega, by omega, .inl (by omega), by simp, ?_, ?_, ?_, ?_⟩
  · unfold localReader
    iterate 5 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold localReader
    iterate 4 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · unfold localReader
    iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  intro i b present
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp present
  change i < 3 at lt
  unfold localReader
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by simp <;> omega)]
    exact read_store _ _ _ _ (x%16).toNat_lt
  · rw [read_disjoint _ _ _ _ _ _ (by simp <;> omega)]
    exact read_store _ _ _ _ (y/16).toNat_lt
  exact read_store _ _ _ _ (y%16).toNat_lt

private theorem low (x : UInt8) : rv.byte (rv.mask x.toNat 15) = (x%16).toNat :=
  (by decide +kernel : ∀ i : Fin 256,
    rv.byte (rv.mask i.val 15) = (UInt8.ofFin i%16).toNat) x.toFin

private theorem high (x : UInt8) : rv.byte (rv.right x.toNat 4) = (x/16).toNat :=
  (by decide +kernel : ∀ i : Fin 256,
    rv.byte (rv.right i.val 4) = (UInt8.ofFin i/16).toNat) x.toFin

theorem Code.install (code : Code (loadLinked text 0) start policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+195) w a)
    (h : Caller domain v pc p len) (frame : Frame domain v pc w a)
    (first : readLE a 1 (w 2+8) = x.toNat) (second : readLE a 1 (w 2+55) = y.toNat) :
    Link.AtPC text domain s (fuel+17) (start+592)
      (args rv w x.toNat y.toNat) (localReader a (w 2) x y) := by
  have := frame.top
  have := frame.room
  have := h.room
  have size (n : Nat) (h : n ≤ 55) : rv.plus (w 2) n = w 2+n :=
    Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.pack, size 8 (by decide), size 55 (by decide)]
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) first ?_
  refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) second ?_
  rw [size 24 (by decide), size 16 (by decide), size 32 (by decide), size 40 (by decide),
    size 17 (by decide), size 18 (by decide), low x, low y, high y]
  exact Link.Reaches.store rfl (.store rfl (.store rfl
    (.store rfl (.store rfl (.store rfl (.tail _ _ _ _))))))

theorem localReader.live (frame : Frame domain v pc w a) :
    Frame domain v pc (args rv w x.toNat y.toNat) (localReader a (w 2) x y) := by
  unfold args
  iterate 10 refine Frame.write ?_ _ _ (by decide)
  exact frame.keep (fun _ _ _ => rfl) (fun _ lo _ => localReader.keep (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.ShortSignature
