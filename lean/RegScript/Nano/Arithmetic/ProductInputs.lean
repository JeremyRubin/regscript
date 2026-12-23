import RegScript.Nano.Arithmetic.ProductSource
import RegScript.Nano.Walk.Value
import RegScript.Nano.Control.TapeInvocation

namespace RegScript.NanoBase.OperandFrame.ProductALU
open CandidateProbe ControlBranch

abbrev laneWidth := 8 + Width
abbrev inputWidth := 4 * laneWidth

def lane (i : Fin 4) : Layout laneWidth inputWidth :=
  .slice (i.val * laneWidth) (by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)

def pins : Pins inputWidth where
  selector i j := (lane i).pin ⟨j.val,by have := j.isLt; unfold laneWidth; omega⟩
  value i j := (lane i).pin ⟨8+j.val,Nat.add_lt_add_left j.isLt 8⟩

private def pairRow (sel : UInt8) (v : RowSource n) (j : Fin laneWidth) : Source n :=
  if j.val < 8 then .literal (sel.toBitVec.getLsbD j.val)
  else v ⟨j.val-8,by have bound : j.val < 8+Width := j.isLt; have pos : 0 < Width := (by decide); omega⟩

/-- Each lane keeps the actual selector alongside the complete row.
Numeric coercion depends on both, even for an empty zero vector. -/
def capture (src : Layout n m) (p : Inputs n cells) (buf : Layout inputWidth m)
    (code : Fin 4 → BytePins m) (i : Fin 4) : Plan m :=
  .word (code i) 255 fun sel =>
    WalkValue.route src (fun q => src.loadPlan (buf.inside (lane i)) (pairRow sel.toUInt8 q.1))
      (selector p sel)

def gather (src : Layout n m) (p : Inputs n cells) (buf : Layout inputWidth m)
    (code : Fin 4 → BytePins m) : List (Fin 4) → Plan m
  | [] => .action .skip
  | i::rest => (capture src p buf code i).seq (gather src p buf code rest)

private theorem captured (sel : UInt8) (q : Transfer n) (f : Frame n) (i : Fin 4)
    (g : Frame inputWidth) (loaded : (lane i).get g = fun j => (pairRow sel q.1 j).read f) :
    octet g (pins.selector i) = sel ∧ row g (pins.value i) = rowValue f q.1 := by
  constructor
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [octet_at _ _ ⟨j,hj⟩]
    exact (congrFun loaded ⟨j,by unfold laneWidth;omega⟩).trans (by simp [pairRow,hj,Source.read])
  · unfold row
    have eq : (fun j => g (pins.value i j)) = fun j => (q.1 j).read f := by
      funext j
      exact (congrFun loaded ⟨8+j.val,Nat.add_lt_add_left j.isLt 8⟩).trans (by simp [pairRow,show ¬8+j.val<8 by omega])
    rw [eq]
    exact ValueProgram.read_frame _

private theorem apart (i j : Fin 4) (ne : i ≠ j) : before (lane i) (lane j) := by
  intro x
  have bound := x.isLt
  have sep : (i.val+1)*laneWidth ≤ j.val*laneWidth ∨ (j.val+1)*laneWidth ≤ i.val*laneWidth := by
    by_cases lt : i.val < j.val
    · exact .inl (Nat.mul_le_mul_right _ lt)
    · exact .inr (Nat.mul_le_mul_right _ (by omega))
  simp only [Nat.succ_mul] at sep
  simp only [lane,Layout.slice]
  split <;> first | omega | rfl

private theorem load_eq (src : Layout n m) (dst : Layout k m) (off : before src dst)
    (wire : Fin k → Source n) (f : Frame m) :
    eval (src.loadPlan dst wire) f = some (dst.put f (fun j => (wire j).read (src.get f))) := by
  rw [Layout.eval_loadPlan,Layout.load_all _ _ off]

private theorem capture_eq (src : Layout n m) (p : Inputs n cells) (buf : Layout inputWidth m)
    (code : Fin 4 → BytePins m) (i : Fin 4) (f : Frame m) (sel : UInt8)
    (tag : octet f (code i)=sel) (off : before src buf) :
    eval (capture src p buf code i) f =
      ((selector p sel.toNat).eval (src.get f)).map fun q =>
        (buf.inside (lane i)).put f (fun j => (pairRow sel q.1 j).read (src.get f)) := by
  have room : sel.toNat≤255 := by have := sel.toNat_lt;omega
  have sep : before src (buf.inside (lane i)) := by
    intro j; change (buf.localPin (src.pin j)).bind _ = none; rw [off]; rfl
  rw [capture,TapeInvocation.selectWord _ 255 sel.toNat _ f (congrArg UInt8.toNat tag) room,
    show sel.toNat.toUInt8=sel by simp,WalkValue.route_eq]
  cases (selector p sel.toNat).eval (src.get f) with
  | none => rfl
  | some q =>
    simp only [Option.bind_some,Option.map_some,load_eq _ _ sep]

def Saved (p : Inputs n cells) (s : Frame n) (tags : Fin 4 → UInt8)
    (v : Frame inputWidth) (i : Fin 4) : Prop :=
  ∃ q, (selector p (tags i).toNat).eval s = some q ∧
    (lane i).get v = fun j => (pairRow (tags i) q.1 j).read s

theorem gather_eq (src : Layout n m) (p : Inputs n cells) (buf : Layout inputWidth m)
    (code : Fin 4 → BytePins m) (tags : Fin 4 → UInt8) (indices : List (Fin 4))
    (off : before src buf) (safe : ∀ i j, buf.localPin (code i j) = none)
    (f : Frame m) (wire : ∀ i ∈ indices, octet f (code i)=tags i) :
    match eval (gather src p buf code indices) f with
    | none => ∃ i ∈ indices, readAt p (src.get f) (tags i) = none
    | some g =>
      (∀ i ∈ indices, Saved p (src.get f) tags (buf.get g) i) ∧
      (∀ i ∉ indices, (lane i).get (buf.get g) = (lane i).get (buf.get f)) ∧
      (∀ j, buf.localPin j=none → g j=f j) := by
  induction indices generalizing f with
  | nil =>
    change (∀ i ∈ ([] : List (Fin 4)), Saved p (src.get f) tags (buf.get f) i) ∧ _ ∧ _
    simp
  | cons i rest ih =>
    rw [gather,eval,capture_eq _ _ _ _ _ f _ (wire i (by simp)) off]
    cases hit : (selector p (tags i).toNat).eval (src.get f) with
    | none => exact ⟨i,by simp,by simp [readAt,hit]⟩
    | some q =>
      let v := fun j => (pairRow (tags i) q.1 j).read (src.get f)
      let t := (buf.inside (lane i)).put f v
      have outside (j) (hj : buf.localPin j=none) : t j=f j := by
        simp only [t,Layout.put,Layout.inside,hj,Option.bind_none]
      have same : src.get t = src.get f := funext fun j => outside _ (off j)
      have after_ : ∀ k ∈ rest, octet t (code k)=tags k := by
        intro k member
        rw [←wire k (by simp [member])]
        exact congrArg (fun b => UInt8.ofBitVec (bits b)) (funext fun j => outside _ (safe k j))
      have sub := ih t after_
      rw [same] at sub
      simp only [Option.map_some,Option.bind_some]
      change (match eval (gather src p buf code rest) t with
        | none => _
        | some g => _)
      cases ran : eval (gather src p buf code rest) t with
      | none =>
        rw [ran] at sub
        obtain ⟨j,hj,bad⟩ := sub
        exact ⟨j,List.mem_cons_of_mem _ hj,bad⟩
      | some g =>
        rw [ran] at sub
        obtain ⟨saved,other,keep⟩ := sub
        refine ⟨?_,?_,fun j h => (keep j h).trans (outside j h)⟩
        · intro j hj
          by_cases seen : j∈rest
          · exact saved _ seen
          have eq : j=i := (List.mem_cons.mp hj).resolve_right seen
          subst j
          refine ⟨q,hit,?_⟩
          rw [other i seen]
          exact Layout.get_put (buf.inside (lane i)) f v
        · intro j hj
          obtain ⟨ne,miss⟩ : j≠i ∧ j∉rest := by simpa using hj
          rw [other j miss]
          simp only [t,Layout.inside_put,Layout.get_put]
          funext k
          simp only [Layout.get,Layout.put,apart j i ne k]

def indices (accumulate : Bool) : List (Fin 4) :=
  if accumulate then [0,1,2,3] else [0,1]

theorem mem_indices (accumulate : Bool) (i : Fin 4) :
    i ∈ indices accumulate ↔ i.val < 2 ∨ accumulate = true := by
  revert accumulate i; decide

theorem result_missing (accumulate : Bool) (read : Fin 4 → Option UInt64)
    (miss : ∃ i ∈ indices accumulate, read i = none) : result accumulate read = none := by
  obtain ⟨i,mem,bad⟩ := miss
  cases accumulate <;> simp [indices] at mem
  · rcases mem with rfl|rfl <;> simp [result,bad]
  · rcases mem with rfl|rfl|rfl|rfl <;> simp [result,bad]

theorem saved_inputs (accumulate : Bool) (p : Inputs n cells) (s : Frame n)
    (tags : Fin 4 → UInt8) (v : Frame inputWidth)
    (ready : ∀ i ∈ indices accumulate, Saved p s tags v i) :
    (∀ i, i.val < 2 ∨ accumulate=true → fits pins v i) ∧
    result accumulate (operand pins v) = result accumulate (readAt p s ∘ tags) := by
  have pair (i : Fin 4) (used : i ∈ indices accumulate) :
      fits pins v i ∧ operand pins v i = readAt p s (tags i) := by
    obtain ⟨q,hit,got⟩ := ready i used
    obtain ⟨tag,value⟩ := captured _ _ _ _ _ got
    simp only [fits,operand,tag,value,readAt,hit,bind,Option.bind_some,and_true]
    exact ArithmeticCall.selectorExtent p s (tags i) q hit
  refine ⟨fun i used => (pair i ((mem_indices _ _).mpr used)).1,?_⟩
  have eq (i) (used : i ∈ indices accumulate) := (pair i used).2
  cases accumulate
  · simp only [result,Bool.false_eq_true,if_false,Function.comp_apply,eq 0 (by decide),eq 1 (by decide)]
  · simp only [result,if_true,Function.comp_apply,eq 0 (by decide),eq 1 (by decide),
      eq 2 (by decide),eq 3 (by decide)]

end RegScript.NanoBase.OperandFrame.ProductALU
