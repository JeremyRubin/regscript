import RegScript.Nano.Mounted.Cursor

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedCursor
open PresentedWalk CursorState TapeWalk OperandFrame

private theorem wordStore (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    ∀ w ∈ words (pins s bs cs extra),before (store s bs cs extra) w := by
  let st := store s bs cs extra
  apply words_all _ (fun w => before st w)
  · exact before_symm _ _ (controlField_store s bs cs extra 64 32 _)
  · exact before_symm _ _ (controlField_store s bs cs extra 0 32 _)
  · exact before_symm _ _ (controlField_store s bs cs extra 32 32 _)

private theorem distinct (l : Layout k m) (i j : Fin k) (diff : i≠j) : l.pin i≠l.pin j := by
  intro eq;apply diff
  have h := congrArg l.localPin eq
  rwa [l.read_pin,l.read_pin,Option.some.injEq] at h

theorem operandStore (s : PresentedFrame.Shape) (bs cs extra origin pc len : Nat)
    (refs : List (Ordinal (size s bs cs extra))) (f : Frame (size s bs cs extra)) (state : ReleaseMachine.State)
    (h : StoreHolds (StoreFrame.store bs cs) ((store s bs cs extra).get f) state) :
    StoreHolds (StoreFrame.store bs cs)
      ((store s bs cs extra).get (updated (pins s bs cs extra) origin pc len refs f)) state := by
  let st := store s bs cs extra
  let p := pins s bs cs extra
  apply StoreFrame.after_ordinal _ _ _ _ _ h
  intro j flag off
  have keep : p.ordinal.localPin (st.pin j)=none := by
    change (st.inside (StoreFrame.ordinalLayout bs cs)).localPin (st.pin j)=none
    simp [Layout.inside,st.read_pin,off]
  exact unchangedBit p (st.pin j) (fun w inW => wordStore s bs cs extra w inW j) keep
    (distinct st j (StoreFrame.ordinalPresent bs cs) flag) origin pc len refs f

theorem counters (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) (PresentedWalk.counters s bs cs extra) := by
  let p := pins s bs cs extra
  let st := store s bs cs extra
  let lanes := StoreFrame.counters bs cs
  refine ⟨fun w h i => wordStore s bs cs extra w h (lanes.pin i),?_,?_⟩
  · intro i
    change (st.inside (StoreFrame.ordinalLayout bs cs)).localPin (st.pin (lanes.pin i))=none
    simp [Layout.inside,st.read_pin,lanes,StoreFrame.counters_ordinal bs cs i]
  · intro i
    exact distinct st (lanes.pin i) (StoreFrame.ordinalPresent bs cs) (StoreFrame.counters_flag bs cs i)

theorem ages (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) ((store s bs cs extra).inside (StoreFrame.ageFile bs cs)) := by
  let st := store s bs cs extra
  let file := StoreFrame.ageFile bs cs
  refine ⟨fun w h i => wordStore s bs cs extra w h (file.pin i),?_,?_⟩
  · intro i
    change (st.inside (StoreFrame.ordinalLayout bs cs)).localPin (st.pin (file.pin i))=none
    have off := before_symm _ _ (StoreFrame.age_ordinal bs cs) i
    simp [Layout.inside,st.read_pin,file,off]
  · intro i
    apply distinct st (file.pin i) (StoreFrame.ordinalPresent bs cs)
    intro eq
    have bad := StoreFrame.age_present bs cs
    rw [←eq,file.read_pin] at bad
    contradiction

theorem external (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) (PresentedWalk.extension s bs cs extra) := by
  let p := pins s bs cs extra
  let ext := PresentedWalk.extension s bs cs extra
  let st := store s bs cs extra
  have fields : ∀ w ∈ words p,before ext w := words_all p (fun w => before ext w)
    (before_symm _ _ (controlField_extension s bs cs extra 64 32 _)) (before_symm _ _ (controlField_extension s bs cs extra 0 32 _))
    (before_symm _ _ (controlField_extension s bs cs extra 32 32 _))
  have free := extension_store s bs cs extra
  refine ⟨fields,outside_embedding st (StoreFrame.ordinalLayout bs cs) ext free,?_⟩
  intro i eq
  have bad := free i
  change ext.pin i=st.pin (StoreFrame.ordinalPresent bs cs) at eq
  change st.localPin (ext.pin i)=none at bad
  rw [eq,st.read_pin] at bad;contradiction

def guardSlot (s : PresentedFrame.Shape) (bs cs extra : Nat) := controlField s bs cs extra 161 1 (by decide)

theorem guardFree (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    Free (pins s bs cs extra) (guardSlot s bs cs extra) := by
  let p := pins s bs cs extra
  let r := guardSlot s bs cs extra
  let st := store s bs cs extra
  have fields : ∀ w ∈ words p,before r w := words_all p (fun w => before r w)
    (controlField_before s bs cs extra 161 64 1 32 _ _ (by omega))
    (controlField_before s bs cs extra 161 0 1 32 _ _ (by omega))
    (controlField_before s bs cs extra 161 32 1 32 _ _ (by omega))
  have free : before r st := controlField_store s bs cs extra 161 1 _
  refine ⟨fields,outside_embedding st (StoreFrame.ordinalLayout bs cs) r free,?_⟩
  intro i eq
  have bad := free i
  change r.pin i=st.pin (StoreFrame.ordinalPresent bs cs) at eq
  rw [eq,st.read_pin] at bad;contradiction

theorem guardPin (s : PresentedFrame.Shape) (bs cs extra : Nat) :
    (guardSlot s bs cs extra).pin 0=zero s bs cs extra := by rfl

end RegScript.NanoBase.MountedCursor
