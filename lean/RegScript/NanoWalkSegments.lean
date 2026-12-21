import RegScript.Nano.Walk.Fields

namespace RegScript.NanoBase.WalkSegments
open OperandFrame ControlBranch

/-- JOIN has the 520-byte value limit. HASH and CHAIN can assemble up
to 1024 bytes. Each part is copied before the next selector runs. -/
abbrev Buffer := 1024*8
abbrev Next m := Nat → Nat → Plan m

def append (row : Layout Width m) (buffer : Layout Buffer m) (capacity offset n : Nat) (next : Plan m) : Plan m :=
  if fits : offset+n≤1024 ∧ offset+n≤capacity then
    let window := buffer.inside (.slice (8*offset) (by unfold Buffer; omega) : Layout (8*n) Buffer)
    let wire := fun (i : Fin (8*n)) => if h : 11+i.val<Width then .pin ⟨11+i.val,h⟩ else .literal false
    (row.loadPlan window wire).seq next
  else WalkValue.fail

def trimSlot (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (count remove i : Nat) (tail : Body m) : Body m :=
    if hi : i<cs then
      let dst := st.inside (b.slots ⟨i,hi⟩)
      if src : i+remove<count ∧ i+remove<cs then
        (WalkBank.copy (st.inside (b.slots ⟨i+remove,src.2⟩)) dst).seq tail
      else (dst.link (Product.constant (fun _ => false))).seq tail
    else tail

def trim (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (count remove : Nat) : Body m :=
  (List.range count).foldr (trimSlot st b count remove) (WalkBank.setWord (st.inside b.count) (count-remove))

private def trimStep (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (count remove i : Nat) (tail : Plan m) : Plan m :=
  if hi : i<cs then
    let dst := st.inside (b.slots ⟨i,hi⟩)
    if src : i+remove<count ∧ i+remove<cs then
      ((st.inside (b.slots ⟨i+remove,src.2⟩)).loadPlan dst (fun j => .pin j)).seq tail
    else (dst.fillPlan (fun _ => false)).seq tail
  else tail

def trimPlan (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (count remove : Nat) : Plan m :=
  (List.range count).foldr (trimStep st b count remove)
    ((st.inside b.count).fillPlan (fun i => (count-remove).testBit i.val))

theorem trimPlan_eq (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (count remove : Nat) : lower (trimPlan st b count remove) = trim st b count remove := by
  unfold trimPlan trim
  induction List.range count with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldr_cons,trimStep,trimSlot]
    by_cases hi : i<cs
    · by_cases src : i+remove<count ∧ i+remove<cs
      · simp only [dif_pos hi,dif_pos src,lower,Layout.lower_loadPlan,ih,WalkBank.copy]
      · simp only [dif_pos hi,dif_neg src,lower,Layout.lower_fillPlan,ih]
    · simpa only [dif_neg hi] using ih

def takeRows (st : Layout (StoreFrame.size bs cs) m) (b : BankRegion (StoreFrame.size bs cs) cs)
    (buffer : Layout Buffer m) (cap : Nat) (next : Nat → Plan m) : Nat → Nat → Plan m
  | 0, offset => next offset
  | age+1, offset =>
    if h : age<cs then
      let r := st.inside (b.slots ⟨age,h⟩)
      .branch (r.pin live) (.word (rowSize r.pin) 520 fun n =>
        if offset+n≤cap then append r buffer cap offset n (takeRows st b buffer cap next age (offset+n)) else WalkValue.fail)
        WalkValue.fail
    else WalkValue.fail

def gather (st : Layout (StoreFrame.size bs cs) m) (temp : Layout Width m) (buffer : Layout Buffer m)
    (short : 8≤bs) (wire : UlebSelect.BytePins m) (fee : Fee m) (cap : Nat) (next : Next m) :
    Nat → Nat → Nat → Nat → Plan m
  | 0, _, offset, parts => (fee.plan (VM.units parts)).seq (next offset parts)
  | n+1, pc, offset, parts =>
    .word (wire pc) 255 fun tag =>
      if 128≤tag ∧ tag<192 then
        let remove := tag-127
        if parts+remove>64 then WalkValue.fail else
        WalkValue.withBank st ⟨0,by omega⟩ fun b count =>
          if remove≤count then
            takeRows st b buffer cap (fun used => (trimPlan st b count remove).seq
              (gather st temp buffer short wire fee cap next n (pc+1) used (parts+remove))) remove offset
          else WalkValue.fail
      else if parts<64 then
        WalkValue.source st temp short fee tag (.word (rowSize temp.pin) 520 fun size =>
          if offset+size≤cap then append temp buffer cap offset size
            (gather st temp buffer short wire fee cap next n (pc+1) (offset+size) (parts+1)) else WalkValue.fail)
      else WalkValue.fail

def plan (st : Layout (StoreFrame.size bs cs) m) (temp : Layout Width m) (buffer : Layout Buffer m)
    (short : 8≤bs) (wire : UlebSelect.BytePins m) (fee : Fee m) (pc stop cap : Nat) (next : Next m) : Plan m :=
  .word (wire pc) 64 fun n => if pc+1+n=stop then
    (fee.plan (VM.units n)).seq (gather st temp buffer short wire fee cap next n (pc+1) 0 0)
  else WalkValue.fail

def byte (pc : Nat) (i : Fin 8) : Source Buffer :=
  if h : pc<1024 then .pin ⟨8*pc+i.val,by have := i.isLt; unfold Buffer; omega⟩ else .literal false

end RegScript.NanoBase.WalkSegments
