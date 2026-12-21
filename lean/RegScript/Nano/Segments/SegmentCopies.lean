import RegScript.Nano.Segments.SegmentAppend
import RegScript.Nano.Stack.RollRows

set_option maxRecDepth 8192
namespace RegScript.NanoBase.WalkSegments
open OperandFrame CandidateProbe ControlBranch

def Rows (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs) (f : Frame m)
    (xs : List Bytes) : Prop := ∀ i : Fin cs,∀ hi : i.val<xs.length,
  let row := state.inside (b.slots i)
  let x := xs.reverse[i.val]'(by simpa using hi)
  f (row.pin live)=true ∧ valueOf row f=x ∧ x.length≤520

theorem takeList (state : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (buffer : Layout Buffer m) (free : before state buffer) (cap : Nat) (limit : cap≤1024)
    (next : Nat → Plan m) (xs : List Bytes) (bound : xs.length≤cs)
    (initialBytes : Bytes) (room : initialBytes.length≤cap) (f : Frame m) (encoded : Encoded buffer f initialBytes) (rows : Rows state b f xs) :
    let all := initialBytes++xs.flatten
    if all.length≤cap then ∃ g,eval (takeRows state b buffer cap next xs.length initialBytes.length) f=eval (next all.length) g ∧
      Encoded buffer g all ∧ ∀ j,buffer.localPin j=none → g j=f j
    else eval (takeRows state b buffer cap next xs.length initialBytes.length) f=none := by
  induction xs generalizing f initialBytes with
  | nil =>
    simp only [List.flatten_nil,List.append_nil,if_pos room,List.length_nil,takeRows]
    exact ⟨f,rfl,encoded,fun _ _ => rfl⟩
  | cons x rest ih =>
    have k : rest.length<cs := by simp only [List.length_cons] at bound;omega
    let ix : Fin cs := ⟨rest.length,k⟩
    let row := state.inside (b.slots ix)
    obtain ⟨live_,value,small⟩ := rows ix (by simp [ix])
    have last : (x::rest).reverse[rest.length]'(by simp)=x := by simp
    change valueOf row f=(x::rest).reverse[rest.length]'(by simp) at value
    rw [last] at value small
    have num : number f (rowSize row.pin)=x.length := (value_length row f).trans (congrArg List.length value)
    have all : initialBytes++(x::rest).flatten=(initialBytes++x)++rest.flatten := by simp
    have step : eval (takeRows state b buffer cap next (x::rest).length initialBytes.length) f=
        if initialBytes.length+x.length≤cap then
          eval (append row buffer cap initialBytes.length x.length (takeRows state b buffer cap next rest.length (initialBytes.length+x.length))) f
        else none := by
      rw [show (x::rest).length=rest.length+1 from rfl,takeRows,dif_pos k]
      change (if f (row.pin live) then _ else _)=_
      rw [if_pos live_]
      have on (next_ : Nat → Plan m) : eval (.word (rowSize row.pin) 520 next_) f=eval (next_ x.length) f := by
        change (if number f (rowSize row.pin)≤520 then eval (next_ (number f (rowSize row.pin))) f else none)=_
        rw [num,if_pos small]
      change eval (.word (rowSize row.pin) 520 _) f=_
      rw [on]
      by_cases fit : initialBytes.length+x.length≤cap <;>simp only [fit,if_true,if_false] <;>rfl
    rw [all,step]
    by_cases enough : initialBytes.length+x.length≤cap
    · rw [if_pos enough]
      let initialBytes' := initialBytes++x
      have len : initialBytes'.length=initialBytes.length+x.length := List.length_append
      have off : before row buffer := fun j => free ((b.slots ix).pin j)
      obtain ⟨g,copy,ready,keep⟩ := append_eq row buffer off initialBytes x f cap (takeRows state b buffer cap next rest.length (initialBytes.length+x.length))
        encoded value small ⟨Nat.le_trans enough limit,enough⟩
      rw [copy,←len]
      have stateEq : state.get g=state.get f := funext fun j => keep _ (free j)
      have tail : Rows state b g rest := by
        intro i in_
        obtain ⟨was,val,okay⟩ := rows i (by simp;omega)
        have eq : (x::rest).reverse[i.val]'(by simp;omega)=rest.reverse[i.val]'(by simpa using in_) := by
          simp only [List.reverse_cons,List.getElem_append_left (by simpa using in_ : i.val<rest.reverse.length)]
        rw [eq] at val okay
        refine ⟨(congrFun stateEq ((b.slots i).pin live)).trans was,?_,okay⟩
        unfold valueOf;rw [Layout.inside_get,stateEq];exact val
      have result := ih (by omega) initialBytes' (len ▸ enough) g ready tail
      by_cases okay : (initialBytes'++rest.flatten).length≤cap
      · rw [if_pos okay] at result ⊢
        obtain ⟨z,ran,final,unchanged⟩ := result
        exact ⟨z,ran,final,fun j off_ => (unchanged j off_).trans (keep j off_)⟩
      · rw [if_neg okay] at result ⊢;exact result
    · rw [if_neg enough,if_neg (by simp;omega : ¬((initialBytes++x)++rest.flatten).length≤cap)]

end RegScript.NanoBase.WalkSegments
