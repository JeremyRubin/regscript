import RegScript.NanoOperandWrite
import RegScript.NanoOperandReadProof

namespace RegScript.NanoBase.OperandFrame
open Auth BankProgram ReleaseMachine

theorem before_symm (a : Layout n frame) (b : Layout m frame) (off : before a b) : before b a := by
  intro i
  cases h : a.localPin (b.pin i) with
  | none => rfl
  | some j =>
    have eq := a.pin_read _ _ h
    have no := off j
    rw [eq,b.read_pin] at no
    contradiction

private theorem getter (r : Layout n frame) (w : Layout m frame) (apart : before r w) (f : Frame frame) (v : Frame m) :
    r.get (w.put f v) = r.get f := by
  funext i; simp [Layout.get,Layout.put,apart i]

def rowsAt (rs : List (Layout Width frame)) (f : Frame frame) := rs.map fun r => r.get f

theorem shifted_rows (a : Layout Width frame) (rs : List (Layout Width frame)) (f : Frame frame)
    (apart : (a::rs).Pairwise before) :
    rowsAt rs (shifted a rs f) = rowsAt ((a::rs).take rs.length) f := by
  induction rs generalizing a with
  | nil => rfl
  | cons b rs ih =>
    obtain ⟨_,parts⟩ := List.pairwise_cons.mp apart
    have rest := List.pairwise_cons.mp parts
    unfold rowsAt at *
    simp only [shifted,List.length_cons,List.take_succ_cons,List.map_cons,Layout.get_put,List.cons.injEq,true_and]
    rw [←ih b parts]
    apply List.map_congr_left
    intro r mem
    exact getter _ _ (before_symm _ _ (rest.1 r mem)) _ _

def valueOf (r : Layout Width frame) (f : Frame frame) := decodeRow 520 (r.get f)

def stackValues (w : WriteInputs frame cells) (f : Frame frame) : List Bytes :=
  let count := number f w.count.pin
  ((((List.finRange cells).map w.slots).take count).map (valueOf · f)).reverse

def snapshot (w : WriteInputs frame cells) (f : Frame frame) (st : State) : State :=
  {st with
    registers := fun i => valueOf (w.register i) f
    banks := st.banks.modifyHead (fun b => {b with values := stackValues w f})}

structure WriteApart (w : WriteInputs frame cells) : Prop where
  valueReg : ∀ i, before w.value (w.register i)
  regs : ∀ i j, i≠j → before (w.register i) (w.register j)
  slots : (w.value::(List.finRange cells).map w.slots).Pairwise before
  countSlot : ∀ i, before w.count (w.slots i)
  regSlot : ∀ r i, before (w.register r) (w.slots i)
  regCount : ∀ r, before (w.register r) w.count

structure WriteHolds (w : WriteInputs frame cells) (f : Frame frame) (st : State) : Prop where
  reg : ∀ i, valueOf (w.register i) f = st.registers i
  present : f w.stackPresent = st.banks.head?.isSome
  count : ∀ b, st.banks.head? = some b → number f w.count.pin = b.values.length
  values : ∀ b, st.banks.head? = some b → stackValues w f = b.values
  width : ∀ b, st.banks.head? = some b → number f w.width = b.shape.width
  varWidth : ∀ b, st.banks.head? = some b → f w.variableWidth = b.shape.isVariable
  capacity : ∀ b, st.banks.head? = some b → number f w.capacity = b.shape.capacity
  room : ∀ b, st.banks.head? = some b → b.shape.capacity ≤ cells ∧ b.shape.width ≤ 520

theorem value_length (r : Layout Width frame) (f : Frame frame) : number f (rowSize r.pin) = (valueOf r f).length :=
  size_eq f r.pin

private theorem count_reg (w : WriteInputs frame cells) (apart : WriteApart w) (reg : Fin 15) (f : Frame frame) :
    number (written w f (.register reg)) w.count.pin = number f w.count.pin := by
  exact congrArg (fun v : Frame 64 => (CandidateProbe.bits v).toNat)
    (getter w.count (w.register reg) (before_symm _ _ (apart.regCount reg)) f (w.value.get f))

private theorem values_reg (w : WriteInputs frame cells) (apart : WriteApart w) (reg : Fin 15) (f : Frame frame) :
    stackValues w (written w f (.register reg)) = stackValues w f := by
  unfold stackValues
  rw [count_reg _ apart]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro r mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
  exact congrArg (decodeRow 520) (getter _ _ (before_symm _ _ (apart.regSlot reg i)) f _)

theorem count_stack (w : WriteInputs frame cells) (f : Frame frame) (c : Nat) (bound : c+1 < 2^64) :
    number (written w f (.stack c)) w.count.pin = c+1 := by
  apply number_of _ _ _ bound
  intro i
  exact congrFun (w.count.get_put _ _) i

private theorem values_stack (w : WriteInputs frame cells) (apart : WriteApart w) (f : Frame frame) (c : Nat)
    (count : number f w.count.pin=c) (room : c < cells) (bound : c+1 < 2^64) :
    stackValues w (written w f (.stack c)) = stackValues w f ++ [valueOf w.value f] := by
  let all := (List.finRange cells).map w.slots
  let rs := firstSlots w c
  have len : rs.length = c+1 := by simp [rs,firstSlots]; omega
  have sub : (w.value::rs).Sublist (w.value::all) := List.Sublist.cons_cons _ (List.take_sublist ..)
  have shift := shifted_rows w.value rs f (apart.slots.sublist sub)
  have take : rs.take c = all.take c := by simp [rs,firstSlots,all,List.take_take]
  rw [len,List.take_succ_cons,take] at shift
  have rows : rowsAt rs (written w f (.stack c)) = rowsAt rs (shifted w.value rs f) := by
    apply List.map_congr_left
    intro r member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take member)
    exact getter _ _ (before_symm _ _ (apart.countSlot i)) _ _
  have result := congrArg (fun v => (v.map (decodeRow 520)).reverse) (rows.trans shift)
  unfold stackValues
  rw [count_stack _ _ _ bound,count]
  simpa [rowsAt,rs,firstSlots,all,valueOf,List.map_map,Function.comp_def] using result

private theorem regs_after_push (w : WriteInputs frame cells) (apart : WriteApart w) (f : Frame frame)
    (count : Nat) (i : Fin 15) : (w.register i).get (written w f (.stack count)) = (w.register i).get f := by
  rw [written,getter (w.register i) w.count (apart.regCount i)]
  funext j
  apply shifted_other
  intro r mem
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take mem)
  exact apart.regSlot i k j

private theorem register_snapshot (w : WriteInputs frame cells) (f : Frame frame) (st : State)
    (apart : WriteApart w) (ok : WriteHolds w f st) (r : Fin 15) :
    snapshot w (written w f (.register r)) st =
      {st with registers := fun i => if i.val=r.val then valueOf w.value f else st.registers i} := by
  have regs : (fun i => valueOf (w.register i) (written w f (.register r))) =
      fun i => if i.val=r.val then valueOf w.value f else st.registers i := by
    funext i
    by_cases same : i.val=r.val
    · have eq := Fin.ext same; subst i
      simp only [valueOf,written,Layout.get_put,if_true]
    · rw [if_neg same,←ok.reg i,valueOf,valueOf,written,getter _ _ (apart.regs i r (fun eq => same (congrArg Fin.val eq)))]
  unfold snapshot
  rw [regs,values_reg _ apart]
  congr 1
  cases h : st.banks with
  | nil => rfl
  | cons b rest => simp [ok.values b (by simp [h])]

private theorem stack_snapshot (w : WriteInputs frame cells) (f : Frame frame) (st : State)
    (apart : WriteApart w) (ok : WriteHolds w f st) (b : Bank) (tail : List Bank)
    (keep : st.banks=b::tail) (room : b.values.length < cells) (bound : b.values.length+1 < 2^64) :
    snapshot w (written w f (.stack b.values.length)) st =
      {st with banks := {b with values := b.values ++ [valueOf w.value f]}::tail} := by
  have regs : (fun i => valueOf (w.register i) (written w f (.stack b.values.length))) = st.registers := by
    funext i; rw [valueOf,regs_after_push _ apart]; exact ok.reg i
  have hd : st.banks.head?=some b := by simp [keep]
  unfold snapshot
  rw [regs,values_stack _ apart f _ (ok.count b hd) room bound,ok.values b hd,keep]
  rfl

private theorem nativeReg (st : State) (dst : Nat) (value : Bytes) (ordinary : dst ≠ 15) :
    ReleaseMachine.write dst value st = if dst < 15 ∧ value.length ≤ 520 then
      some ((),{st with registers := fun i => if i.val=dst then value else st.registers i}) else none := by
  unfold ReleaseMachine.write
  rw [if_neg ordinary]
  by_cases h : dst < 15 ∧ value.length ≤ 520 <;> simp only [guard,h,↓reduceIte] <;> rfl

private theorem nativePush (st : State) (value : Bytes) (b : Bank) (rest : List Bank) (haveBank : st.banks=b::rest) :
    ReleaseMachine.write 15 value st = if b.shape.accepts value && b.values.length < b.shape.capacity then
      some ((),{st with banks := {b with values:=b.values++[value]}::rest}) else none := by
  have bank_ : bank 0 st = some (b,st) := by simp [bank,haveBank]
  simp only [ReleaseMachine.write,if_true,push,bind,StateT.bind,bank_,Option.bind_some]
  by_cases room : b.values.length < b.shape.capacity
  · cases fits : b.shape.accepts value <;>
      simp only [BankStorage.push,room,fits,decide_true,Bool.false_or,Bool.and_true,guard,↓reduceIte,
        Bool.false_eq_true,bind]
    · rfl
    · change some ((),{st with banks := st.banks.set 0 {b with values:=b.values++[value]}}) = _
      rw [haveBank]; rfl
  · simp only [BankStorage.push,room,decide_false,Bool.false_or,Bool.and_false,guard,Bool.false_eq_true,if_false,bind]; rfl

private theorem pushAction_eq (w : WriteInputs frame cells) (f : Frame frame) (st : State) (ok : WriteHolds w f st)
    (b : Bank) (hd : st.banks.head?=some b) (len : Nat) :
    (pushAction w len).eval f =
      if (len ≤ b.shape.width ∧ (b.shape.isVariable ∨ len = b.shape.width) ∧ b.values.length < b.shape.capacity) then
        some (.stack b.values.length) else none := by
  have exists_ := ok.present
  rw [hd] at exists_
  have limits := ok.room b hd
  simp only [pushAction,Route.eval,exists_,Option.isSome_some,if_true,ok.width b hd,if_pos (show b.shape.width<521 by omega)]
  by_cases width : len ≤ b.shape.width
  · rw [if_pos width]
    cases varMode : b.shape.isVariable <;> by_cases same : len=b.shape.width <;>
      simp [width,same,Route.eval,ok.varWidth b hd,varMode,ok.count b hd,ok.capacity b hd,show b.shape.capacity<cells+1 by omega]
  · simp [width,Route.eval]

/-- Observe the register file and live bank-zero rows in the resulting
frame. All other release state fields are preserved by the operation. -/
theorem write_release (w : WriteInputs frame cells) (f : Frame frame) (st : State) (dst : Nat)
    (apart : WriteApart w) (ok : WriteHolds w f st) (wire : number f w.dst=dst) :
    (run (write w) f).map (fun g => ((),snapshot w g st)) =
      ReleaseMachine.write dst (valueOf w.value f) st := by
  let v := valueOf w.value f
  rw [write_eq _ _ apart.valueReg apart.slots,destination,Route.eval,wire]
  by_cases code : dst<16
  · rw [if_pos code,Route.eval,value_length]
    by_cases stack : dst=15
    · rw [stack]
      simp only [dif_neg (show ¬15<15 by decide)]
      cases banks : st.banks with
      | nil =>
        have no := ok.present
        rw [banks] at no
        have empty : bank 0 st = none := by simp [bank,banks]
        by_cases len : v.length<521 <;>
          simp [pushAction,Route.eval] at no ⊢ <;>
          simp [v] at len <;> simp [len,no,ReleaseMachine.write,push,bind,StateT.bind,empty]
      | cons b tail =>
        have hd : st.banks.head?=some b := by simp [banks]
        have lim := ok.room b hd
        rw [nativePush _ _ b tail banks]
        change (Option.map _ (Option.map _ (if v.length<521 then _ else none))) = _
        by_cases len : v.length<521
        · rw [if_pos len,pushAction_eq _ _ _ ok b hd]
          by_cases accept : v.length ≤ b.shape.width ∧ (b.shape.isVariable ∨ v.length = b.shape.width) ∧ b.values.length < b.shape.capacity
          · have gate : (b.shape.accepts v && decide (b.values.length < b.shape.capacity)) = true := by
              simpa [BankStorage.Shape.accepts,and_assoc,or_comm] using accept
            have bounded : b.shape.capacity < 2^64 := (ok.capacity b hd) ▸ (CandidateProbe.bits (fun i => f (w.capacity i))).isLt
            rw [if_pos accept,Option.map_some,Option.map_some,stack_snapshot w f st apart ok b tail banks (by omega) (by omega),if_pos gate]
          · have gate : (b.shape.accepts v && decide (b.values.length < b.shape.capacity)) = false := by
              simpa [BankStorage.Shape.accepts,and_assoc,or_comm] using accept
            rw [if_neg accept,Option.map_none,Option.map_none,gate]; rfl
        · have gate : b.shape.accepts v = false := by simp [BankStorage.Shape.accepts,show ¬v.length ≤ b.shape.width by omega]
          rw [if_neg len,Option.map_none,Option.map_none,gate]; rfl
    · have reg : dst<15 := by omega
      rw [nativeReg _ _ _ stack]
      by_cases good : (valueOf w.value f).length < 521
      · rw [if_pos good,dif_pos reg,Route.eval,Option.map_some,Option.map_some,register_snapshot _ _ _ apart ok,
          if_pos (show dst<15 ∧ (valueOf w.value f).length≤520 by omega)]
      · rw [if_neg good,Option.map_none,Option.map_none,if_neg (by omega)]
  · rw [if_neg code,Option.map_none,Option.map_none,nativeReg _ _ _ (by omega),if_neg (by omega)]

end RegScript.NanoBase.OperandFrame
