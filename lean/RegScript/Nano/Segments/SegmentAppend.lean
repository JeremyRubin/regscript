import RegScript.Nano.Walk.Segments
import RegScript.Nano.Walk.Equal

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSegments
open OperandFrame ControlBranch

def Encoded (buffer : Layout Buffer m) (f : Frame m) (xs : Bytes) : Prop :=
  ∀ pos (h : pos<xs.length) (i : Fin 8),(byte pos i).read (buffer.get f)=xs[pos].toBitVec.getLsbD i.val

theorem append_eq (row : Layout Width m) (buffer : Layout Buffer m) (apart : before row buffer)
    (xs segment : Bytes) (f : Frame m) (cap : Nat) (next : Plan m) (input : Encoded buffer f xs)
    (value : valueOf row f=segment) (small : segment.length≤520)
    (room : xs.length+segment.length≤1024 ∧ xs.length+segment.length≤cap) :
    ∃ g, eval (append row buffer cap xs.length segment.length next) f=eval next g ∧ Encoded buffer g (xs++segment) ∧
      ∀ j,buffer.localPin j=none → g j=f j := by
  let chunk : Layout (8*segment.length) Buffer := Layout.slice (8*xs.length) (by unfold Buffer;omega)
  let window := buffer.inside chunk
  let wire := fun (i : Fin (8*segment.length)) => if h : 11+i.val<Width then Source.pin ⟨11+i.val,h⟩ else .literal false
  let g := window.put f (fun i => (wire i).read (row.get f))
  refine ⟨g,?_,?_,?_⟩
  · rw [append,dif_pos room,eval,Layout.eval_loadPlan,Layout.load_all row window (outside_embedding buffer chunk row apart),Option.bind_some]
  · intro pos inside bit
    have total : pos<1024 := by simp only [List.length_append] at inside;omega
    let pin : Fin Buffer := ⟨8*pos+bit.val,by have := bit.isLt;unfold Buffer;omega⟩
    change (byte pos bit).read (buffer.get g)=_
    rw [byte,dif_pos total]
    change g (buffer.pin pin)=_
    have src : buffer.localPin (buffer.pin pin)=some pin := buffer.read_pin pin
    by_cases old : pos<xs.length
    · have outside : window.localPin (buffer.pin pin)=none := by
        change (buffer.localPin (buffer.pin pin)).bind chunk.localPin=none
        simp [src,chunk,Layout.slice,show ¬8*xs.length≤pin.val by dsimp [pin];have := bit.isLt;omega]
      simp only [g,Layout.put,outside,List.getElem_append_left old]
      simpa [byte,total,pin,Source.read,Layout.get] using input pos old bit
    · have fit : pos-xs.length<segment.length := by simp only [List.length_append] at inside;omega
      let i : Fin (8*segment.length) := ⟨8*(pos-xs.length)+bit.val,by have := bit.isLt;omega⟩
      have local_ : chunk.localPin pin=some i := by
        have lo : 8*xs.length≤pin.val := by dsimp [pin];omega
        have hi : pin.val<8*xs.length+8*segment.length := by dsimp [pin];have := bit.isLt;rw [List.length_append] at inside;omega
        simp only [chunk,Layout.slice,lo,hi,and_self,dif_pos]
        congr 1;apply Fin.ext;dsimp [pin,i];omega
      have within : window.localPin (buffer.pin pin)=some i := by
        change (buffer.localPin (buffer.pin pin)).bind chunk.localPin=some i
        rw [src,Option.bind_some,local_]
      have fitRow : 11+i.val<Width := by dsimp [i];have := bit.isLt;change _<4171;omega
      simp only [g,Layout.put,within,wire,dif_pos fitRow,Source.read,List.getElem_append_right (Nat.le_of_not_gt old)]
      have original := WalkEqual.row_byte row f (pos-xs.length) (value ▸ fit) bit (by omega)
      simp only [Layout.get,i]
      simpa only [value,Nat.add_assoc] using original.symm
  · intro j off
    have external : window.localPin j=none := by change (buffer.localPin j).bind chunk.localPin=none;rw [off];rfl
    simp only [g,Layout.put,external]

end RegScript.NanoBase.WalkSegments
