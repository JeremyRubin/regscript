import RegScript.BaseRounds
import RegScript.CSourceBaseHashPathRounds

namespace RegScript.CSource.ReleaseHashRounds
open VM HashExec

def chain (fromC : Bool) (ctx : Context) (parts : List Bytes) (width size first stop : Nat)
    (state : Bytes) : Option Bytes := do
  guard (1 ≤ width ∧ width ≤ 8 ∧ first ≤ stop ∧ stop ≤ 255)
  if fromC then rounds ctx parts width size first (stop-first) state
  else BaseMode.chain ctx parts.flatten width size first (stop-first) state

theorem chain_eq (ctx : Context) (parts : List Bytes) (w n first stop : Nat) (state : Bytes) :
    chain true ctx parts w n first stop state = chain false ctx parts w n first stop state := by
  unfold chain
  simp only [guard, ↓reduceIte, Bool.false_eq_true]
  split
  · rename_i h
    rw [BaseMode.chain_eq, rounds_eq _ _ _ _ _ _ _ h.1 h.2.1 (by omega)]
  · rfl

/-- Serialize the original index before hashing a leaf. Parent
rounds use the shifted index in the same eight-byte buffer. -/
def leaf (ctx : Context) (pre : Bytes) (width size index : Nat) (node : Bytes) : Option Bytes := do
  let addr ← WordStore.pathBytes width index.toUInt64
  let parts := [pre,bigEndian 0 width,addr,node]
  digestN ctx (parts.take HashPath.rules.leafCount) size

theorem leaf_eq (ctx : Context) (pre : Bytes) (width size index : Nat) (node : Bytes)
    (widthOK : width ≤ 8) (fits : index < 256^width) :
    leaf ctx pre width size index node =
      hashN ctx size [pre,bigEndian 0 width,bigEndian index width,node].flatten := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < 256) widthOK
  have cast : index.toUInt64.toNat = index := Nat.mod_eq_of_lt (by change index < 256^8; omega)
  simp only [leaf,PathRounds.stored_address _ _ widthOK,PathRounds.address_eq,cast,bind,Option.bind_some,
    digestN_eq,HashPath.first.2]
  rfl

def path (fromC : Bool) (ctx : Context) (pre : Bytes) (width size index depth : Nat)
    (node siblings : Bytes) : Option Bytes := do
  guard (1 ≤ width ∧ width ≤ 8 ∧ size ≤ 520 ∧ index < 256^width ∧ depth ≤ 127 ∧ siblings.length = depth*size)
  if fromC then PathRounds.run ctx pre width size 0 index depth siblings node
  else (BaseMode.path ctx pre width size 0 index depth node {stream := siblings}).map Prod.fst

theorem path_eq (ctx : Context) (pre : Bytes) (width size index depth : Nat) (node siblings : Bytes) :
    path true ctx pre width size index depth node siblings =
      path false ctx pre width size index depth node siblings := by
  unfold path
  simp only [guard, ↓reduceIte, Bool.false_eq_true]
  split
  · rename_i h
    have steps := PathRounds.levels_eq ctx pre width size 0 index depth node {stream := siblings}
      (by dsimp; omega) h.2.2.1 (by omega) ⟨h.1,h.2.1⟩ h.2.2.2.1
    have shape := h.2.2.2.2.2
    rw [BaseMode.path_eq, steps]
    simp [← shape]
    cases PathRounds.run ctx pre width size 0 index depth siblings node <;> rfl
  · rfl

end RegScript.CSource.ReleaseHashRounds
