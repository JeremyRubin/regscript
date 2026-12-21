import RegScript.Nano.Storage.StorePush
import RegScript.Nano.Stack.OtherBank

namespace RegScript.NanoBase.WalkBank
open OperandFrame ControlBranch
open BankProgram (field decodeRow)

def occupiedRow (v : Frame Width) : Frame Width := fun i => if i=live then true else v i

@[simp] theorem occupiedRow_value (v : Frame Width) : decodeRow 520 (occupiedRow v)=decodeRow 520 v := by
  have same (start n : Nat) (positive : 0<start) : field (occupiedRow v) start n=field v start n := by
    unfold field
    congr 1; funext acc i
    split
    · next h =>
      have ne : (⟨start+i,h⟩ : Fin Width)≠live := by intro eq; have z := congrArg Fin.val eq; change start+i=0 at z; omega
      simp [occupiedRow,ne]
    · rfl
  apply List.ext_getElem
  · simp [decodeRow,same 1 10 (by decide)]
  · intro i _ _; simp [decodeRow,same (11+8*i) 8 (by omega)]

private theorem stamped (h : Layout Width m) (x : Frame m) (rs : List (Layout Width m))
    (distinct : ∀ r∈rs,before r h) :
    rowsAt (h::rs) (fun j => if j=h.pin live then true else x j) = occupiedRow (h.get x)::rowsAt rs x := by
  simp only [rowsAt,List.map_cons,List.cons.injEq]
  constructor
  · funext i
    have injective : h.pin i=h.pin live ↔ i=live := ⟨fun eq => by simpa [h.read_pin] using congrArg h.localPin eq,congrArg h.pin⟩
    simp [Layout.get,occupiedRow,injective]
  · apply List.map_congr_left; intro r inside
    funext i; have ne : r.pin i≠h.pin live := by
      intro eq; have off := distinct r inside i; rw [eq,h.read_pin] at off; contradiction
    simp [Layout.get,ne]

structure Insertion (src : Layout Width m) (count : Layout 64 m) (rs : List (Layout Width m))
    (used : Nat) (f g : Frame m) : Prop where
  length : count.get g=fun i => used.testBit i.val
  contents : rowsAt rs g=occupiedRow (src.get f)::rowsAt (rs.take (rs.length-1)) f
  outside : ∀ j,count.localPin j=none → (∀ r∈rs,r.localPin j=none) → g j=f j

theorem placed_eq (src : Layout Width m) (count : Layout 64 m) (rs : List (Layout Width m)) (used : Nat) (f : Frame m)
    (nonempty : rs≠[]) (off : (src::rs).Pairwise before) (space : ∀ r∈rs,before r count) :
    ∃ g,placed count src rs used f=some g ∧ Insertion src count rs used f g := by
  cases rs with
  | nil => contradiction
  | cons head rs =>
    let old := shifted src (head::rs) f
    let mid := fun j => if j=head.pin live then true else old j
    let g := count.put mid (fun i => used.testBit i.val)
    have reads : rowsAt (head::rs) g=rowsAt (head::rs) mid := by
      apply List.map_congr_left
      intro r yes; funext i; simp [g,Layout.get,Layout.put,space r yes i]
    have distinct : ∀ r∈rs,before r head := fun r yes => before_symm _ _ ((List.pairwise_cons.mp (List.pairwise_cons.mp off).2).1 r yes)
    have post := shifted_rows src (head::rs) f off
    change head.get old::rowsAt rs old = src.get f::rowsAt ((head::rs).take rs.length) f at post
    have pair := List.cons.inj post
    refine ⟨g,rfl,⟨Layout.get_put ..,?_,?_⟩⟩
    · rw [reads,stamped _ old _ distinct,pair.1,pair.2]; simp
    · intro j ct no
      have untouched := shifted_other src (head::rs) f j no
      have ne : j≠head.pin live := by intro same; have bad := no head (by simp); rw [same,head.read_pin] at bad; contradiction
      simp [g,Layout.put,ct,mid,ne,old,untouched]

end RegScript.NanoBase.WalkBank
