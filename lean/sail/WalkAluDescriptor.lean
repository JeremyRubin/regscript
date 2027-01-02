import WalkAluPolicyCode

/-! The policy reader lives entirely below the ALU spills. Its position
starts at zero and advances independently of the caller's program reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Grouped

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len site policy fuel sp : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {x y kind : UInt8}

def readerRAM (a : RAM) (sp : Nat) (y : UInt8) :=
  let a := storeLE a 1 (sp+37) y.toNat
  let a := storeLE a 8 (sp+8) (sp+36)
  let a := storeLE a 8 (sp+16) 2
  storeLE a 8 (sp+24) 0

theorem readerRAM.keep {i : Nat} (away : i < sp+8 ∨ sp+38 ≤ i) :
    readerRAM a sp y i = a i := by
  unfold readerRAM
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem readerRAM.input (room : sp+80 < 2^64) (first : readLE a 1 (sp+36) = x.toNat) :
    OperandReader (sp+8) (sp+36) 2 (readerRAM a sp y) [x,y] := by
  refine ⟨by omega, by omega, .inr (by omega), by simp, ?_, ?_, ?_, ?_⟩
  · unfold readerRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · unfold readerRAM
    rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · exact read_store _ _ _ _ (by decide)
  intro i b present
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp present
  change i < 2 at lt
  unfold readerRAM
  rw [read_disjoint _ _ _ _ _ _ (by simp; omega), read_disjoint _ _ _ _ _ _ (by simp; omega),
    read_disjoint _ _ _ _ _ _ (by simp; omega)]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · rw [read_disjoint _ _ _ _ _ _ (by simp)]
    exact first
  exact read_store _ _ _ _ y.toNat_lt

theorem PolicyCode.install (code : PolicyCode (loadLinked text 0) site policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+63) w a)
    (room : w 2+80 < 2^64) (rom : KindTable domain a)
    (safe : 0x1c938+10 ≤ w 2 ∨ w 2+80 ≤ 0x1c938)
    (op : Extensions.Alu.kinds[w 10]? = some kind) (second : w 11 = y.toNat) :
    Link.AtPC text domain s (fuel+10) (site+73)
      (descriptorRegs rv w kind.toNat) (readerRAM a (w 2) y) := by
  obtain ⟨mapped, value⟩ := rom op
  have mode : w 10 < 10 := (Array.getElem?_eq_some_iff.mp op).choose
  have size (n : Nat) (h : n ≤ 37) : rv.plus (w 2) n = w 2+n :=
    Nat.mod_eq_of_lt (by omega)
  have addr : rv.plus (rv.plus (rv.plus 0x1d000 (2^64-1736)) (w 10)) 0 = 0x1c938 + w 10 := by
    change rv.plus (rv.plus 0x1c938 (w 10)) 0 = _
    rw [show rv.plus 0x1c938 (w 10) = 0x1c938 + w 10 from Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (by decide)
  rw [code.setup, addr, size 37 (by decide), second]
  refine Link.Reaches.store (show rv.byte y.toNat = y.toNat from Nat.mod_eq_of_lt y.toNat_lt) ?_
  refine Link.Reaches.load mapped ((read_disjoint _ _ _ _ _ _ (by omega)).trans value) ?_
  rw [size 8 (by decide), size 16 (by decide), size 24 (by decide), size 36 (by decide)]
  exact Link.Reaches.store rfl (.store rfl (.store rfl (.tail _ _ _ _)))

theorem readerRAM.nested (h : Caller domain v pc p len)
    (n : Nested layout domain v pc u m w a) :
    Nested layout domain v pc u m w (readerRAM a (w 2) y) := by
  unfold readerRAM
  rw [n.sp]
  iterate 4 refine Nested.store ?_ h (layout.inner h (by decide) (by decide)) _
  exact n

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Grouped
