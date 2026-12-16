import RegScript.NanoCursorState
import RegScript.NanoPresentedWalk

set_option maxRecDepth 8192

namespace RegScript.NanoBase.MountedCursor
open PresentedWalk CursorState OperandFrame

private theorem each (p : TapeWalk.Pins n m) (q : Layout 32 m → Prop)
    (a : q p.origin) (b : q p.position) (c : q p.endPos) : ∀ r ∈ words p, q r := by
  intro r h
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with eq|eq|eq <;> subst r <;> assumption

private theorem apart (src : Layout k n) (dst : Layout w n) (off : before src dst)
    (i : Fin k) (j : Fin w) : src.pin i≠dst.pin j := by
  intro eq
  have no := off i
  rw [eq,dst.read_pin] at no
  contradiction

theorem separate (s : PresentedFrame.Shape) (bs cs extra : Nat) : Separate (pins s bs cs extra) := by
  let p := pins s bs cs extra
  let st := store s bs cs extra
  have bank : ∀ r ∈ words p, before r st := each p (fun r => before r st)
    (controlField_store s bs cs extra 64 32 _) (controlField_store s bs cs extra 0 32 _)
    (controlField_store s bs cs extra 32 32 _)
  refine ⟨controlField_before s bs cs extra 64 0 32 32 _ _ (by omega),
    controlField_before s bs cs extra 64 32 32 32 _ _ (by omega),
    controlField_before s bs cs extra 0 32 32 32 _ _ (by omega),?_,?_,?_⟩
  · intro r h;exact outside_embedding st (StoreFrame.ordinalLayout bs cs) r (bank r h)
  · intro r h i;exact apart r st (bank r h) i (StoreFrame.ordinalPresent bs cs)
  · change (st.inside (StoreFrame.ordinalLayout bs cs)).localPin (st.pin (StoreFrame.ordinalPresent bs cs))=none
    simp [Layout.inside,st.read_pin,StoreFrame.ordinal_before_flag]

theorem loops (s : PresentedFrame.Shape) (bs cs extra : Nat) : LoopCells (pins s bs cs extra) := by
  let p := pins s bs cs extra
  let st := store s bs cs extra
  refine ⟨?_,?_⟩
  · intro i
    let a := 162+8*i.val
    let l := loopIndex s bs cs extra i
    have fields : ∀ r ∈ words p, before l r := each p (fun r => before l r)
      (controlField_before s bs cs extra a 64 8 32 _ _ (by omega))
      (controlField_before s bs cs extra a 0 8 32 _ _ (by omega))
      (controlField_before s bs cs extra a 32 8 32 _ _ (by omega))
    have other : before l st := controlField_store s bs cs extra a 8 _
    exact ⟨fields,outside_embedding st (StoreFrame.ordinalLayout bs cs) l other,fun j => apart l st other j (StoreFrame.ordinalPresent bs cs)⟩
  · intro i j different
    exact controlField_before s bs cs extra (162+8*i.val) (162+8*j.val) 8 8 _ _ (by omega)

theorem scanned (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) (PresentedWalk.scanned s bs cs extra) := by
  let p := pins s bs cs extra
  let sc := PresentedWalk.scanned s bs cs extra
  let st := store s bs cs extra
  have fields : ∀ r ∈ words p, before sc r := each p (fun r => before sc r)
    (scanned_controlField s bs cs extra 64 32 _) (scanned_controlField s bs cs extra 0 32 _)
    (scanned_controlField s bs cs extra 32 32 _)
  have other : before sc st := scanned_store s bs cs extra
  exact ⟨fields,outside_embedding st (StoreFrame.ordinalLayout bs cs) sc other,fun j => apart sc st other j (StoreFrame.ordinalPresent bs cs)⟩

theorem stream (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) (PresentedWalk.streamPosition s bs cs extra) := by
  let p := pins s bs cs extra
  let r := PresentedWalk.streamPosition s bs cs extra
  let st := store s bs cs extra
  have fields : ∀ x ∈ words p, before r x := each p (fun x => before r x)
    (controlField_before s bs cs extra 96 64 64 32 _ _ (by omega))
    (controlField_before s bs cs extra 96 0 64 32 _ _ (by omega))
    (controlField_before s bs cs extra 96 32 64 32 _ _ (by omega))
  have other : before r st := controlField_store s bs cs extra 96 64 _
  exact ⟨fields,outside_embedding st (StoreFrame.ordinalLayout bs cs) r other,fun j => apart r st other j (StoreFrame.ordinalPresent bs cs)⟩

end RegScript.NanoBase.MountedCursor
