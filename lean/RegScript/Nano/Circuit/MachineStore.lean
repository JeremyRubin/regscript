import RegScript.Nano.Operand.Store

namespace RegScript.NanoBase.OperandFrame
open BankProgram ReleaseMachine

/-- Mutable bank rows and metadata, all in caller-owned layouts. Their
slot order is newest first. Ordinary and explicit bank operations
address the same count and value bits. -/
structure BankRegion (frame cells : Nat) where
  present : Fin frame
  width : Fin 10 → Fin frame
  variableWidth : Fin frame
  capacity : Fin 64 → Fin frame
  count : Layout 64 frame
  slots : Fin cells → Layout Width frame

structure MachineStore (frame banks cells : Nat) where
  register : Fin 15 → Layout Width frame
  bank : Fin banks → BankRegion frame cells

structure StoreHolds (s : MachineStore frame banks cells) (f : Frame frame) (st : State) : Prop where
  reg : ∀ i, valueOf (s.register i) f = st.registers i
  installed : ∀ i, f (s.bank i).present = (st.banks[i.val]?).isSome
  count : ∀ (i : Fin banks) (b : Bank), st.banks[i.val]? = some b →
    number f (s.bank i).count.pin = b.values.length
  capacity : ∀ (i : Fin banks) (b : Bank), st.banks[i.val]? = some b → number f (s.bank i).capacity = b.shape.capacity
  width : ∀ (i : Fin banks) (b : Bank), st.banks[i.val]? = some b → number f (s.bank i).width = b.shape.width
  variableWidth : ∀ (i : Fin banks) (b : Bank), st.banks[i.val]? = some b → f (s.bank i).variableWidth = b.shape.isVariable
  room : ∀ (i : Fin banks) (b : Bank), st.banks[i.val]? = some b →
    b.values.length ≤ b.shape.capacity ∧ 0 < b.shape.capacity ∧ b.shape.capacity ≤ cells ∧ b.shape.width ≤ 520
  occupied : ∀ (id : Fin banks) (b : Bank), st.banks[id.val]? = some b → ∀ i,
    f (((s.bank id).slots i).pin live) = decide (i.val < b.values.length)
  value : ∀ (id : Fin banks) (b : Bank), st.banks[id.val]? = some b → ∀ i (inside : i.val < b.values.length),
    valueOf ((s.bank id).slots i) f = b.values.reverse[i.val]'(by simpa using inside)

def BankRegion.reader (b : BankRegion frame cells) : BankPins frame cells := ⟨b.present,b.count.pin,(b.slots · |>.pin)⟩

def MachineStore.reader (s : MachineStore frame banks cells) (shortIDs : 8 ≤ banks)
    (selector : Fin 8 → Fin frame) (present : Fin frame) (ordinal : Fin 64 → Fin frame) : Inputs frame cells :=
  ⟨selector,present,ordinal,(s.register · |>.pin),fun i => (s.bank ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩).reader⟩

def BankRegion.writer (b : BankRegion frame cells) (reg : Fin 15 → Layout Width frame)
    (v : Layout Width frame) (dst : Fin 8 → Fin frame) : WriteInputs frame cells :=
  ⟨dst,v,reg,b.present,b.width,b.variableWidth,b.capacity,b.count,b.slots⟩

def MachineStore.writer (s : MachineStore frame banks cells) (stack : 0<banks) (v : Layout Width frame) (dst : Fin 8 → Fin frame) :=
  (s.bank ⟨0,stack⟩).writer s.register v dst

theorem StoreHolds.reader (s : MachineStore frame banks cells) (ok : StoreHolds s f st)
    (shortIDs : 8≤banks) (selector : Fin 8 → Fin frame) (present : Fin frame) (ordinal : Fin 64 → Fin frame)
    (ord : Option Nat) (o : (if f present then some (number f ordinal) else none)=ord) :
    Holds (s.reader shortIDs selector present ordinal) f st ord where
  register := ok.reg
  ordinal := o
  installed i := ok.installed ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩
  count i := ok.count ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩
  room i b h := by
    have r := ok.room ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩ b h
    exact Nat.le_trans r.1 r.2.2.1
  occupied i := ok.occupied ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩
  payload i := ok.value ⟨i.val,Nat.lt_of_lt_of_le i.isLt shortIDs⟩

theorem StoreHolds.writer (s : MachineStore frame banks cells) (ok : StoreHolds s f st)
    (stack : 0<banks) (v : Layout Width frame) (dst : Fin 8 → Fin frame) :
    WriteHolds (s.writer stack v dst) f st := by
  let id : Fin banks := ⟨0,stack⟩
  have first : st.banks[id.val]? = st.banks.head? := by cases st.banks <;> rfl
  have hx (b : Bank) (yes : st.banks.head?=some b) : st.banks[id.val]?=some b := first.trans yes
  refine ⟨ok.reg,(ok.installed id).trans (congrArg Option.isSome first),fun b h => ok.count id b (hx b h),?_,
    fun b h => ok.width id b (hx b h),fun b h => ok.variableWidth id b (hx b h),fun b h => ok.capacity id b (hx b h),
    fun b h => (ok.room id b (hx b h)).2.2⟩
  intro b h
  have count := ok.count id b (hx b h)
  have cap := ok.room id b (hx b h)
  have bound : b.values.length≤cells := by omega
  unfold stackValues
  change ((((List.finRange cells).map (s.bank id).slots).take (number f (s.bank id).count.pin)).map (valueOf · f)).reverse = b.values
  rw [count,←List.reverse_inj, List.reverse_reverse]
  apply List.ext_getElem
  · simp [Nat.min_eq_left bound]
  · intro k _ inside
    have ki : k<cells := Nat.lt_of_lt_of_le (by simpa using inside) bound
    simp only [List.getElem_map,List.getElem_take,List.getElem_finRange]
    exact ok.value id b (hx b h) ⟨k,ki⟩ (by simpa using inside)

end RegScript.NanoBase.OperandFrame
