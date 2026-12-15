import RegScript.NanoMachineStore

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine BankProgram
def rows (banks cells : Nat) := 16 + banks*(1+cells)
def size (banks cells : Nat) := rows banks cells * Width

def bankCount (st : State) := max 8 st.banks.length
def cellCount (st : State) := st.banks.foldl (fun n b => max n b.shape.capacity) 0

private def reg (i : Fin 15) : Fin (rows banks cells) := ⟨i.val,by have := i.isLt; unfold rows; omega⟩
private def metadata (banks cells : Nat) : Fin (rows banks cells) := ⟨15,by unfold rows; omega⟩

private def location (b : Fin banks) (i : Fin (1+cells)) : Fin (rows banks cells) :=
  ⟨16 + b.val*(1+cells) + i.val,by
    have less : b.val*(1+cells)+i.val < (b.val+1)*(1+cells) := by rw [Nat.add_mul]; have := i.isLt; omega
    have total := Nat.mul_le_mul_right (1+cells) (show b.val+1≤banks from b.isLt)
    unfold rows; omega⟩

private def segment (r : Fin (rows banks cells)) (offset : Nat) (range : offset+n ≤ Width) : Layout n (size banks cells) :=
  Layout.slice (r.val*Width+offset) (by
    have total := Nat.mul_le_mul_right Width (show r.val+1≤rows banks cells from r.isLt)
    rw [Nat.add_mul,Nat.one_mul] at total; unfold size; omega)

def row (r : Fin (rows banks cells)) : Layout Width (size banks cells) := segment r 0 (by omega)
private def header (b : Fin banks) (cells : Nat) := location b (⟨0,by omega⟩ : Fin (1+cells))
private def slotRow (b : Fin banks) (i : Fin cells) := location b (⟨i.val+1,by have := i.isLt; omega⟩ : Fin (1+cells))

def bank (b : Fin banks) (cells : Nat) : BankRegion (size banks cells) cells where
  present := (row (header b cells)).pin ⟨0,by decide⟩
  variableWidth := (row (header b cells)).pin ⟨1,by decide⟩
  width := (segment (header b cells) 2 (show 2+10 ≤ Width by decide)).pin
  count := segment (header b cells) 12 (by decide)
  capacity := (segment (header b cells) 76 (show 76+64 ≤ Width by decide)).pin
  slots i := row (slotRow b i)

def store (banks cells : Nat) : MachineStore (size banks cells) banks cells :=
  ⟨fun i => row (reg i),fun b => bank b cells⟩

def instructionByte (banks cells : Nat) (slot : Fin 16) : Fin 8 → Fin (size banks cells) :=
  (segment (metadata banks cells) (8*slot.val) (show 8*slot.val+8 ≤ Width by have := slot.isLt; change _≤4171; omega)).pin

def ordinalPresent (banks cells : Nat) := (row (metadata banks cells)).pin ⟨128,by decide⟩
def ordinal (banks cells : Nat) := (segment (metadata banks cells) 129 (show 129+64 ≤ Width by decide)).pin

private def headerBits : Option Bank → Frame Width
  | none => fun _ => false
  | some b => fun i => if i.val=0 then true else if i.val=1 then b.shape.isVariable
      else if i.val<12 then b.shape.width.testBit (i.val-2)
      else if i.val<76 then b.values.length.testBit (i.val-12) else b.shape.capacity.testBit (i.val-76)

private def instruction (ops : Fin 16 → UInt8) (ord : Option Nat) : Frame Width := fun i =>
  if h : i.val<128 then (ops ⟨i.val/8,by omega⟩).toNat.testBit (i.val%8)
  else if i.val=128 then ord.isSome else (ord.getD 0).testBit (i.val-129)

private def contents (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) (r : Fin (rows banks cells)) : Frame Width :=
  if reg : r.val < 15 then encodeValue 520 (st.registers ⟨r.val,reg⟩)
  else if r.val=15 then instruction ops ord else
    let offset := r.val-16
    let b := st.banks[offset/(1+cells)]?
    let pos := offset%(1+cells)
    if pos=0 then headerBits b else
      match b.bind (fun b => b.values.reverse[pos-1]?) with
      | none => fun _ => false
      | some v => encodeValue 520 v

def encode (banks cells : Nat) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) : Frame (size banks cells) :=
  Compile.pack (fun r => contents (banks:=banks) (cells:=cells) st ops ord r)

private theorem span_eq (r : Fin (rows banks cells)) (offset : Nat) (h : offset+n≤Width)
    (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) (i : Fin n) :
    encode banks cells st ops ord ((segment r offset h).pin i) =
      contents (banks:=banks) (cells:=cells) st ops ord r ⟨offset+i.val,by have := i.isLt; omega⟩ := by
  have eq : (segment r offset h).pin i = Compile.wire r (⟨offset+i.val,by have := i.isLt; omega⟩ : Fin Width) := by
    apply Fin.ext; change r.val*Width+offset+i.val = r.val*Width+(offset+i.val); omega
  rw [eq]; exact congrFun (congrFun (Compile.view_pack (fun q => contents st ops ord q)) r) _

private theorem row_eq (r : Fin (rows banks cells)) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) :
    (row r).get (encode banks cells st ops ord) = contents (banks:=banks) (cells:=cells) st ops ord r := by
  funext j
  have eq := span_eq r 0 (show 0+Width≤Width by omega) st ops ord j
  simpa only [row,Layout.get,Nat.zero_add] using eq

private theorem contents_reg (i : Fin 15) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) :
    contents st ops ord (reg (banks:=banks) (cells:=cells) i) = encodeValue 520 (st.registers i) := by
  unfold contents; rw [dif_pos (show (reg (banks:=banks) (cells:=cells) i).val < 15 from i.isLt)]; rfl

private theorem contents_meta (banks cells : Nat) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) :
    contents st ops ord (metadata banks cells) = instruction ops ord := by
  rw [contents,dif_neg (show ¬(metadata banks cells).val<15 from Nat.lt_irrefl 15),if_pos (show (metadata banks cells).val=15 from rfl)]

private theorem read_bank (b : Fin banks) (i : Fin (1+cells)) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat) :
    contents st ops ord (location b i) =
      if i.val=0 then headerBits (st.banks[b.val]?) else
        match (st.banks[b.val]?).bind (fun bk => bk.values.reverse[i.val-1]?) with
        | none => fun _ => false
        | some v => encodeValue 520 v := by
  have small := i.isLt
  have div : (b.val*(1+cells)+i.val)/(1+cells) = b.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt small,Nat.zero_add]
  have mod : (b.val*(1+cells)+i.val)%(1+cells) = i.val := by rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt small]
  have skip : 16+b.val*(1+cells)+i.val-16=b.val*(1+cells)+i.val := by omega
  rw [contents,dif_neg (show ¬(location b i).val<15 by change ¬16+b.val*(1+cells)+i.val<15; omega),
    if_neg (show (location b i).val≠15 by change 16+b.val*(1+cells)+i.val≠15; omega)]
  dsimp only [location]
  rw [skip,div,mod]

private theorem read_header (b : Fin banks) (cells : Nat) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat) :
    contents st ops ord (header b cells) = headerBits (st.banks[b.val]?) := by
  rw [header,read_bank,if_pos rfl]

private theorem read_slot (id : Fin banks) (i : Fin cells) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat) :
    (row (slotRow id i)).get (encode banks cells st ops ord) =
      match st.banks[id.val]?.bind (fun b => b.values.reverse[i.val]?) with
      | none => fun _ => false
      | some v => encodeValue 520 v := by
  rw [row_eq,slotRow,read_bank]; simp

def validBank (cells : Nat) (b : Bank) := decide (b.values.length ≤ b.shape.capacity ∧
  0 < b.shape.capacity ∧ b.shape.capacity ≤ cells ∧ b.shape.capacity < 2^64 ∧ b.shape.width ≤ 520) &&
    b.values.all (fun v => v.length ≤ 520)

/-- Check the bounds needed to represent a mathematical release state
in this finite grid. Scratch and unused value bits need no assumptions. -/
def fits (banks cells : Nat) (st : State) := decide (st.banks.length≤banks) &&
  (List.finRange 15).all (fun i => (st.registers i).length ≤ 520) && st.banks.all (validBank cells)

private theorem headerBit (id : Fin banks) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat)
    (k : Fin Width) :
    encode banks cells st ops ord ((row (header id cells)).pin k) = headerBits (st.banks[id.val]?) k := by
  exact congrFun ((row_eq (header id cells) st ops ord).trans (read_header id cells st ops ord)) k

theorem holds (banks cells : Nat) (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) (ok : fits banks cells st) :
    StoreHolds (store banks cells) (encode banks cells st ops ord) st := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,forall_const] at ok
  have regOK := ok.1.2
  have incoming (id : Fin banks) (b : Bank) (yes : st.banks[id.val]?=some b) :
      (b.values.length ≤ b.shape.capacity ∧ 0<b.shape.capacity ∧ b.shape.capacity ≤ cells ∧
        b.shape.capacity < 2^64 ∧ b.shape.width ≤ 520) ∧ (∀ v ∈ b.values, v.length ≤ 520) := by
    simpa [validBank] using ok.2 b (List.mem_of_getElem? yes)
  constructor
  · intro i
    unfold valueOf
    change decodeRow 520 ((row (reg i)).get _) = _
    rw [row_eq,contents_reg]; exact decode_encode 520 _ (regOK i) (regOK i)
  · intro id
    change (encode banks cells st ops ord) ((row (header id cells)).pin ⟨0,by decide⟩) = _
    rw [headerBit]; cases st.banks[id.val]? <;> rfl
  · intro id b yes
    have lim := (incoming id b yes).1
    apply number_of _ _ b.values.length (by omega)
    intro i
    have eq := span_eq (header id cells) 12 (show 12+64≤Width by decide) st ops ord i
    rw [read_header,yes] at eq
    have small := i.isLt
    simpa [store,bank,headerBits,show 12+i.val≠0 by omega,show 12+i.val≠1 by omega,
      show ¬12+i.val<12 by omega,show 12+i.val<76 by omega] using eq
  · intro id b yes
    apply number_of _ _ b.shape.capacity (incoming id b yes).1.2.2.2.1
    intro i
    have eq := span_eq (header id cells) 76 (show 76+64≤Width by decide) st ops ord i
    rw [read_header,yes] at eq
    simpa [store,bank,headerBits,show 76+i.val≠0 by omega,show 76+i.val≠1 by omega,
      show ¬76+i.val<12 by omega,show ¬76+i.val<76 by omega] using eq
  · intro id b yes
    have lim := (incoming id b yes).1
    apply number_of _ _ b.shape.width (by omega)
    intro i
    have eq := span_eq (header id cells) 2 (show 2+10≤Width by decide) st ops ord i
    rw [read_header,yes] at eq
    have small := i.isLt
    simpa [store,bank,headerBits,show 2+i.val≠0 by omega,show 2+i.val≠1 by omega,show 2+i.val<12 by omega] using eq
  · intro id b yes
    change (encode banks cells st ops ord) ((row (header id cells)).pin ⟨1,by decide⟩) = _
    rw [headerBit,yes]; rfl
  · intro id b yes
    have lim := (incoming id b yes).1; omega
  · intro id b yes age
    have val := congrFun (read_slot id age st ops ord) live
    rw [yes,Option.bind_some] at val
    by_cases h : age.val<b.values.length
    · have inv : age.val<b.values.reverse.length := by simpa using h
      have size := (incoming id b yes).2 _ (List.mem_reverse.mp (List.getElem_mem inv))
      rw [getElem?_pos b.values.reverse age.val inv] at val
      have occupied : encodeValue 520 b.values.reverse[age.val] live = true := by
        change decide (b.values.reverse[age.val].length ≤ 520) = true; exact decide_eq_true size
      change (row (slotRow id age)).get _ live = decide (age.val<b.values.length)
      rw [decide_eq_true h]; exact val.trans occupied
    · rw [getElem?_neg b.values.reverse age.val (by simpa using h)] at val
      simpa [h,Layout.get,store,bank] using val
  · intro id b yes age h
    have val := read_slot id age st ops ord
    have inv : age.val<b.values.reverse.length := by simpa using h
    have size := (incoming id b yes).2 _ (List.mem_reverse.mp (List.getElem_mem inv))
    rw [yes,Option.bind_some,getElem?_pos b.values.reverse age.val inv] at val
    change decodeRow 520 ((row (slotRow id age)).get _) = _
    rw [val,decode_encode _ _ size size]

theorem instruction_eq (banks cells : Nat) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat) (i : Fin 16) :
    number (encode banks cells st ops ord) (instructionByte banks cells i) = (ops i).toNat := by
  apply number_of _ _ _ (ops i).toNat_lt
  intro j
  have small : 8*i.val+j.val < 128 := by have := i.isLt; have := j.isLt; omega
  rw [instructionByte,span_eq]
  rw [contents_meta,instruction,dif_pos small]
  have u : (⟨(8*i.val+j.val)/8,by omega⟩ : Fin 16)=i := by apply Fin.ext; change (8*i.val+j.val)/8=i.val; have := j.isLt; omega
  rw [u,show (8*i.val+j.val)%8=j.val by have := j.isLt; omega]

theorem ordinal_eq (banks cells : Nat) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat)
    (fits : ∀ x ∈ ord, x < 2^64) :
    (if encode banks cells st ops ord (ordinalPresent banks cells) then
      some (number (encode banks cells st ops ord) (ordinal banks cells)) else none) = ord := by
  have present : encode banks cells st ops ord (ordinalPresent banks cells) = ord.isSome := by
    have eq := congrFun ((row_eq (metadata banks cells) st ops ord).trans (contents_meta banks cells st ops ord)) (⟨128,by decide⟩ : Fin Width)
    exact eq
  rw [present]
  cases ord with
  | none => rfl
  | some o =>
    simp only [Option.isSome_some,if_true,Option.some.injEq]
    apply number_of _ _ _ (fits o rfl)
    intro i
    rw [ordinal,span_eq]
    rw [contents_meta]; simp [instruction,show ¬129+i.val<128 by omega,show 129+i.val≠128 by omega]

end RegScript.NanoBase.OperandFrame.StoreFrame
