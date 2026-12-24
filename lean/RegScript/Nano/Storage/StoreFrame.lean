import RegScript.Nano.Control.RecordLayout
import RegScript.Nano.Circuit.MachineStore
import RegScript.Nano.Meter.ExecMeter

namespace RegScript.NanoBase.OperandFrame.StoreFrame
open ReleaseMachine BankProgram
abbrev baseRows (banks cells : Nat) := 16 + banks*(1+cells)
def rows (banks cells : Nat) := baseRows banks cells + 2
def size (banks cells : Nat) := rows banks cells * Width

def bankCount (st : State) := max 8 st.banks.length
def cellCount (st : State) := st.banks.foldl (fun n b => max n b.shape.capacity) 0

private def reg (i : Fin 15) : Fin (rows banks cells) := ⟨i.val,by have := i.isLt; unfold rows baseRows; omega⟩
private def metadata (banks cells : Nat) : Fin (rows banks cells) := ⟨15,by unfold rows baseRows; omega⟩

private def location (b : Fin banks) (i : Fin (1+cells)) : Fin (rows banks cells) :=
  ⟨16 + b.val*(1+cells) + i.val,by
    have less : b.val*(1+cells)+i.val < (b.val+1)*(1+cells) := by rw [Nat.add_mul]; have := i.isLt; omega
    have total := Nat.mul_le_mul_right (1+cells) (show b.val+1≤banks from b.isLt)
    unfold rows baseRows; omega⟩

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

/-- Descriptor lanes in an execution bank header, including its live
count and the full zero-extended capacity used by operand routing. -/
def bankConfig (b : Fin banks) (cells : Nat) : Layout 140 (size banks cells) :=
  segment (header b cells) 0 (by decide)

def store (banks cells : Nat) : MachineStore (size banks cells) banks cells :=
  ⟨fun i => row (reg i),fun b => bank b cells⟩

def instructionLayout (banks cells : Nat) (slot : Fin 16) : Layout 8 (size banks cells) :=
  segment (metadata banks cells) (8*slot.val) (show 8*slot.val+8 ≤ Width by have := slot.isLt; change _≤4171; omega)

def argumentLayout (banks cells : Nat) : Layout 40 (size banks cells) :=
  segment (metadata banks cells) 0 (by decide)

theorem argumentPin (banks cells : Nat) (r : Fin 5) (j : Fin 8) :
    (argumentLayout banks cells).pin (Compile.wire r j) =
      (instructionLayout banks cells (r.castLE (by decide))).pin j := by
  apply Fin.ext
  change _+0+(r.val*8+j.val)=_+8*r.val+j.val
  simp [Nat.mul_comm 8,Nat.add_assoc]

def instructionByte (banks cells : Nat) (slot : Fin 16) := (instructionLayout banks cells slot).pin

def ordinalPresent (banks cells : Nat) := (row (metadata banks cells)).pin ⟨128,by decide⟩
def ordinalLayout (banks cells : Nat) := segment (metadata banks cells) 129 (show 129+64 ≤ Width by decide)
def ordinal (banks cells : Nat) := (ordinalLayout banks cells).pin

theorem ordinal_before_flag (banks cells : Nat) :
    (ordinalLayout banks cells).localPin (ordinalPresent banks cells)=none := by
  simp [ordinalLayout,ordinalPresent,row,segment,Layout.slice]

def counters (banks cells : Nat) : Layout 128 (size banks cells) :=
  segment (metadata banks cells) 193 (by decide)

def counterResult (banks cells : Nat) : Layout 129 (size banks cells) :=
  segment (metadata banks cells) 193 (by decide)

theorem counterResult_pin (banks cells : Nat) (i : Fin 128) :
    (counterResult banks cells).pin ⟨i.val,by have := i.isLt; omega⟩ = (counters banks cells).pin i := rfl

/-- Program-wide cursor ages are disjoint from all value slots. Only
declared slots need a representation in the persistent frame. -/
def ageFile (bs cs : Nat) : Layout 8160 (size bs cs) :=
  Layout.slice (baseRows bs cs * Width) (by unfold size rows; rw [Nat.add_mul (baseRows bs cs) 2]; change _+8160≤_+8342; omega)

def cursor (bs cs : Nat) (i : Fin 255) : Layout 32 (size bs cs) :=
  (ageFile bs cs).inside (.slice (32*i.val) (by have := i.isLt; omega))

def cursorAge (p : Layout (size bs cs) m) (i : Fin 255) := p.inside (cursor bs cs i)

structure Ages (bs cs : Nat) (f : Frame (size bs cs)) (ages : List Nat) : Prop where
  room : ages.length ≤ 255
  slot : ∀ (j : Fin 255) (n : Nat), ages[j.val]?=some n → number f (cursor bs cs j).pin=n

theorem Ages.zero (bs cs : Nat) (f : Frame (size bs cs)) (n : Nat) (bound : n≤255)
    (zero : (ageFile bs cs).get f=fun _ => false) : Ages bs cs f (List.replicate n 0) := by
  refine ⟨by simpa,?_⟩
  intro j v slot
  have value := List.mem_of_getElem? slot
  have eq : v=0 := (List.mem_replicate.mp value).2
  subst v
  apply number_of _ _ _ (by decide)
  intro i
  rw [Nat.zero_testBit]
  exact congrFun zero (⟨32*j.val+i.val,by have := i.isLt; have := j.isLt; omega⟩ : Fin 8160)

theorem Ages.keep {bs cs : Nat} {f g : Frame (size bs cs)} {ages : List Nat} (h : Ages bs cs f ages)
    (same : (ageFile bs cs).get g=(ageFile bs cs).get f) : Ages bs cs g ages := by
  refine ⟨h.room,?_⟩
  intro j n hit
  have eq : (cursor bs cs j).get g=(cursor bs cs j).get f :=
    congrArg (Layout.get (Layout.slice (32*j.val) (by have := j.isLt;omega) : Layout 32 8160)) same
  exact (congrArg (fun bits : Frame 32 => (CandidateProbe.bits bits).toNat) eq).trans (h.slot j n hit)

theorem cursor_sep {i j : Fin 255} (bs cs : Nat) (ne : i≠j) :
    before (cursor bs cs i) (cursor bs cs j) := by
  intro k
  have := k.isLt
  have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
  simp [cursor,Layout.inside,Layout.slice,(ageFile bs cs).read_pin]
  omega

private theorem locationSmall (id : Fin bs) (i : Fin (1+cs)) : (location id i).val<baseRows bs cs := by
  have less : id.val*(1+cs)+i.val < (id.val+1)*(1+cs) := by rw [Nat.add_mul]; have := i.isLt; omega
  have total := Nat.mul_le_mul_right (1+cs) (show id.val+1≤bs from id.isLt)
  change 16+id.val*(1+cs)+i.val<16+bs*(1+cs); omega

private theorem age_separate (r : Fin (rows bs cs)) (hr : r.val<baseRows bs cs) (start : Nat)
    (bound : start+w≤Width) : before (segment r start bound) (ageFile bs cs) := by
  intro i
  have := i.isLt
  have space := Nat.mul_le_mul_right Width hr
  rw [Nat.succ_mul] at space
  simp [segment,ageFile,Layout.slice]; omega

theorem age_register (bs cs : Nat) (i : Fin 15) : before ((store bs cs).register i) (ageFile bs cs) :=
  age_separate _ (by change i.val<16+bs*(1+cs);have := i.isLt;omega) 0 (by decide)

theorem age_header (id : Fin bs) (cs : Nat) : before (bankConfig id cs) (ageFile bs cs) :=
  age_separate _ (locationSmall id _) 0 (by decide)

theorem age_count (id : Fin bs) (cs : Nat) : before (bank id cs).count (ageFile bs cs) :=
  age_separate _ (locationSmall id _) 12 (by decide)

theorem age_slot (id : Fin bs) (idx : Fin cs) : before ((bank id cs).slots idx) (ageFile bs cs) :=
  age_separate _ (locationSmall id _) 0 (by decide)

theorem age_meter (bs cs : Nat) : before (counterResult bs cs) (ageFile bs cs) :=
  age_separate _ (by change 15<16+bs*(1+cs); omega) 193 (by decide)

theorem age_counters (bs cs : Nat) : before (counters bs cs) (ageFile bs cs) :=
  age_separate _ (by change 15<16+bs*(1+cs); omega) 193 (by decide)

theorem age_ordinal (bs cs : Nat) : before (ordinalLayout bs cs) (ageFile bs cs) :=
  age_separate _ (by change 15<16+bs*(1+cs); omega) 129 (by decide)

theorem age_present (bs cs : Nat) : (ageFile bs cs).localPin (ordinalPresent bs cs)=none :=
  age_separate (metadata bs cs) (by change 15<16+bs*(1+cs);omega) 0
    (show 0+Width≤Width by decide) ⟨128,by decide⟩

theorem age_arguments (bs cs : Nat) : before (argumentLayout bs cs) (ageFile bs cs) :=
  age_separate _ (by change 15<16+bs*(1+cs); omega) 0 (by decide)

theorem after_ages (bs cs : Nat) (f g : Frame (size bs cs)) (st : State) (old : StoreHolds (store bs cs) f st)
    (off : ∀ j, (ageFile bs cs).localPin j=none → g j=f j) : StoreHolds (store bs cs) g st := by
  have get {w : Nat} (r : Fin (rows bs cs)) (offset : Nat) (fits : offset+w ≤ Width) (small : r.val<baseRows bs cs) :
      (segment r offset fits).get g = (segment r offset fits).get f := by
    funext i
    exact off _ (age_separate r small offset fits i)
  have headerSame (id : Fin bs) := get (header id cs) 0 (by decide : 0+Width≤Width) (locationSmall _ _)
  have values (id : Fin bs) (i : Fin cs) := get (slotRow id i) 0 (by decide : 0+Width≤Width) (locationSmall _ _)
  have numeric {w : Nat} (r : Fin (rows bs cs)) (offset : Nat) (h : offset+w≤Width) (small : r.val<baseRows bs cs) :
      number g (segment r offset h).pin = number f (segment r offset h).pin :=
    congrArg (fun v : Frame w => (CandidateProbe.bits v).toNat) (get r offset h small)
  exact {
    reg i := (congrArg (decodeRow 520) (get (reg i) 0 (by decide : 0+Width≤Width)
      (by change i.val<16+bs*(1+cs); have := i.isLt;omega))).trans (old.reg i)
    installed i := (congrFun (headerSame i) ⟨0,by decide⟩).trans (old.installed i)
    count i b h := (numeric (w:=64) (header i cs) 12 (by decide) (locationSmall _ _)).trans (old.count i b h)
    capacity i b h := (numeric (w:=64) (header i cs) 76 (by decide) (locationSmall _ _)).trans (old.capacity i b h)
    width i b h := (numeric (w:=10) (header i cs) 2 (by decide) (locationSmall _ _)).trans (old.width i b h)
    variableWidth i b h := (congrFun (headerSame i) ⟨1,by decide⟩).trans (old.variableWidth i b h)
    room := old.room
    occupied id b yes i := (congrFun (values id i) live).trans (old.occupied id b yes i)
    value id b yes i h := (congrArg (decodeRow 520) (values id i)).trans (old.value id b yes i h) }

private def headerBits : Option Bank → Frame Width
  | none => fun _ => false
  | some b => fun i => if i.val=0 then true else if i.val=1 then b.shape.isVariable
      else if i.val<12 then b.shape.width.testBit (i.val-2)
      else if i.val<76 then b.values.length.testBit (i.val-12) else b.shape.capacity.testBit (i.val-76)

private def instruction (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) : Frame Width := fun i =>
  if h : i.val<128 then (ops ⟨i.val/8,by omega⟩).toNat.testBit (i.val%8)
  else if i.val=128 then ord.isSome else if i.val<193 then (ord.getD 0).testBit (i.val-129)
  else (ExecMeter.encode (ExecMeter.ofState st)).getLsbD (i.val-193)

private def contents (st : State) (ops : Fin 16 → UInt8) (ord : Option Nat) (r : Fin (rows banks cells)) : Frame Width :=
  if reg : r.val < 15 then encodeValue 520 (st.registers ⟨r.val,reg⟩)
  else if r.val=15 then instruction st ops ord
  else if baseRows banks cells ≤ r.val then fun j =>
    let bit := (r.val - baseRows banks cells) * Width + j.val
    ((st.ages[bit/32]?).getD 0).testBit (bit%32)
  else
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
    contents st ops ord (metadata banks cells) = instruction st ops ord := by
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
    if_neg (show (location b i).val≠15 by change 16+b.val*(1+cells)+i.val≠15; omega),
    if_neg (Nat.not_le_of_gt (locationSmall b i))]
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
  rw [instructionByte,instructionLayout,span_eq]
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
    rw [ordinal,ordinalLayout,span_eq]
    rw [contents_meta]; simp [instruction,show ¬129+i.val<128 by omega,show 129+i.val≠128 by omega,show 129+i.val < 193 by have := i.isLt; omega]

theorem counters_eq (banks cells : Nat) (st : State) (ops : Fin 16→UInt8) (ord : Option Nat) :
    CandidateProbe.bits ((counters banks cells).get (encode banks cells st ops ord)) = ExecMeter.encode (ExecMeter.ofState st) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [CandidateProbe.bits_at _ ⟨i,hi⟩]
  simp only [Layout.get,counters,span_eq,contents_meta,instruction,
    show ¬193+i<128 by omega,show 193+i≠128 by omega,show ¬193+i<193 by omega,dite_false,if_false,Nat.add_sub_cancel_left]

private theorem segments_before (r q : Fin (rows banks cells)) (different : r ≠ q)
    (ia ib : Nat) (ra : ia+n ≤ Width) (rb : ib+m ≤ Width) :
    before (segment r ia ra) (segment q ib rb) := by
  intro i
  have ne : r.val ≠ q.val := fun eq => different (Fin.ext eq)
  have sep : (r.val+1)*Width ≤ q.val*Width ∨ (q.val+1)*Width ≤ r.val*Width := by
    by_cases lt : r.val<q.val
    · exact .inl (Nat.mul_le_mul_right Width lt)
    · exact .inr (Nat.mul_le_mul_right Width (show q.val+1≤r.val by omega))
  simp only [Nat.add_mul,Nat.one_mul] at sep
  have := i.isLt
  simp [segment,Layout.slice]; omega

theorem configs_before (i j : Fin banks) (cells : Nat) (different : i≠j) :
    before (bankConfig i cells) (bankConfig j cells) := by
  refine segments_before (header i cells) (header j cells) ?_ 0 0 (by decide) (by decide)
  intro eq
  have h := congrArg Fin.val eq
  change 16+i.val*(1+cells)+0 = 16+j.val*(1+cells)+0 at h
  have same : i.val*(1+cells) = j.val*(1+cells) := by omega
  exact different (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) same))

theorem config_register (i : Fin 15) (b : Fin banks) (cells : Nat) :
    before ((store banks cells).register i) (bankConfig b cells) := by
  refine segments_before (reg i) (header b cells) ?_ 0 0 (by decide) (by decide)
  intro eq; have h := congrArg Fin.val eq; have := i.isLt
  change i.val=16+b.val*(1+cells)+0 at h; omega

theorem config_slot (id b : Fin banks) (j : Fin cells) :
    before (((store banks cells).bank id).slots j) (bankConfig b cells) := by
  refine segments_before (slotRow id j) (header b cells) ?_ 0 0 (by decide) (by decide)
  intro eq
  have h := congrArg Fin.val eq
  change 16+id.val*(1+cells)+(j.val+1) = 16+b.val*(1+cells)+0 at h
  have q : id.val*(1+cells)+(j.val+1) = b.val*(1+cells) := by omega
  have m := congrArg (· % (1+cells)) q
  have := j.isLt
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega),Nat.mul_mod_left] at m
  omega

/-- Machine metadata occupies a different row from every register and bank. -/
private theorem after_metadata (bs cs start w : Nat) (extent : start+w≤Width) (f g : Frame (size bs cs)) (st : State)
    (ok : StoreHolds (store bs cs) f st) (same : ∀ j, (segment (metadata bs cs) start extent).localPin j = none → g j = f j) :
    StoreHolds (store bs cs) g st := by
  have get {w : Nat} (r : Fin (rows bs cs)) (offset : Nat) (fits : offset+w ≤ Width) (other : r ≠ metadata bs cs) :
      (segment r offset fits).get g = (segment r offset fits).get f := by
    funext i
    exact same _ (segments_before r (metadata bs cs) other offset start fits extent i)
  have reg (i : Fin 15) : reg i ≠ metadata bs cs := by
    intro eq; have k := congrArg Fin.val eq; change i.val=15 at k; have := i.isLt; omega
  have head (id : Fin bs) : header id cs ≠ metadata bs cs := by
    intro eq; have k := congrArg Fin.val eq; change 16+id.val*(1+cs)+0=15 at k; omega
  have slot (id : Fin bs) (i : Fin cs) : slotRow id i ≠ metadata bs cs := by
    intro eq; have k := congrArg Fin.val eq; change 16+id.val*(1+cs)+(i.val+1)=15 at k; omega
  have headerSame (id : Fin bs) := get (header id cs) 0 (by decide : 0+Width≤Width) (head id)
  have values (id : Fin bs) (i : Fin cs) := get (slotRow id i) 0 (by decide : 0+Width≤Width) (slot id i)
  have numeric {w : Nat} (r : Fin (rows bs cs)) (off : Nat) (h : off+w≤Width) (o : r ≠ metadata bs cs) :
      number g (segment r off h).pin = number f (segment r off h).pin :=
    congrArg (fun v : Frame w => (CandidateProbe.bits v).toNat) (get r off h o)
  exact {
    reg i := (congrArg (decodeRow 520) (get _ 0 (by decide : 0+Width≤Width) (reg i))).trans (ok.reg i)
    installed i := (congrFun (headerSame i) ⟨0,by decide⟩).trans (ok.installed i)
    count i b h := (numeric (w:=64) _ 12 (by decide) (head i)).trans (ok.count i b h)
    capacity i b h := (numeric (w:=64) _ 76 (by decide) (head i)).trans (ok.capacity i b h)
    width i b h := (numeric (w:=10) _ 2 (by decide) (head i)).trans (ok.width i b h)
    variableWidth i b h := (congrFun (headerSame i) ⟨1,by decide⟩).trans (ok.variableWidth i b h)
    room := ok.room
    occupied id b yes i := (congrFun (values id i) live).trans (ok.occupied id b yes i)
    value id b yes i h := (congrArg (decodeRow 520) (values id i)).trans (ok.value id b yes i h) }

theorem after_ordinal (bs cs : Nat) (f g : Frame (size bs cs)) (st : State)
    (ok : StoreHolds (store bs cs) f st)
    (same : ∀ j, j≠ordinalPresent bs cs → (ordinalLayout bs cs).localPin j=none → g j=f j) :
    StoreHolds (store bs cs) g st := by
  let field := segment (metadata bs cs) 128 (show 128+65≤Width by decide)
  apply after_metadata bs cs 128 65 (by decide) f g st ok
  intro j off
  change field.localPin j=none at off
  have flag : field.pin 0=ordinalPresent bs cs := by
    apply Fin.ext;change _+128+0=_+0+128;omega
  apply same
  · intro eq;rw [eq,←flag,field.read_pin] at off;contradiction
  · cases h : (ordinalLayout bs cs).localPin j with
    | none => rfl
    | some i =>
      have pos : field.pin ⟨i.val+1,by have := i.isLt;omega⟩=(ordinalLayout bs cs).pin i := by
        apply Fin.ext;change _+128+(i.val+1)=_+129+i.val;omega
      rw [←(ordinalLayout bs cs).pin_read j i h,←pos,field.read_pin] at off
      contradiction

theorem counters_ordinal (bs cs : Nat) : before (counters bs cs) (ordinalLayout bs cs) := by
  intro i
  simp [counters,ordinalLayout,segment,Layout.slice]

theorem counters_flag (bs cs : Nat) (i : Fin 128) : (counters bs cs).pin i≠ordinalPresent bs cs := by
  intro eq
  have pos := congrArg Fin.val eq
  change _+193+i.val=_+0+128 at pos;omega

theorem after_counters (bs cs : Nat) (f g : Frame (size bs cs)) (st : State)
    (ok : StoreHolds (store bs cs) f st) (same : ∀ j, (counterResult bs cs).localPin j=none → g j=f j) :
    StoreHolds (store bs cs) g st := after_metadata bs cs 193 129 (by decide) f g st ok same

theorem after_arguments (bs cs : Nat) (f g : Frame (size bs cs)) (st : State)
    (ok : StoreHolds (store bs cs) f st) (same : ∀ j, (argumentLayout bs cs).localPin j=none → g j=f j) :
    StoreHolds (store bs cs) g st := after_metadata bs cs 0 40 (by decide) f g st ok same

theorem arguments_counter (bs cs : Nat) (i : Fin 128) :
    (argumentLayout bs cs).localPin ((counters bs cs).pin i)=none := by
  have := i.isLt;simp [argumentLayout,counters,segment,Layout.slice];omega

theorem arguments_ordinal (bs cs : Nat) (i : Fin 64) :
    (argumentLayout bs cs).localPin (ordinal bs cs i)=none := by
  simp [argumentLayout,ordinal,ordinalLayout,segment,Layout.slice];omega

theorem arguments_present (bs cs : Nat) :
    (argumentLayout bs cs).localPin (ordinalPresent bs cs)=none := by
  simp [argumentLayout,ordinalPresent,row,segment,Layout.slice]

theorem counter_instruction (bs cs : Nat) (i : Fin 16) (j : Fin 8) :
    (counterResult bs cs).localPin (instructionByte bs cs i j) = none := by
  have := i.isLt; have := j.isLt; simp [counterResult,instructionByte,instructionLayout,segment,Layout.slice]; omega

theorem registers_before (banks cells : Nat) (i j : Fin 15) (diff : i≠j) :
    before ((store banks cells).register i) ((store banks cells).register j) :=
  by
  refine segments_before (reg i) (reg j) ?_ 0 0 (by decide) (by decide)
  intro eq; apply diff; apply Fin.ext; exact congrArg (fun r : Fin (rows banks cells) => r.val) eq

theorem register_slot_before (i : Fin 15) (b : Fin banks) (j : Fin cells) :
    before ((store banks cells).register i) (((store banks cells).bank b).slots j) := by
  refine segments_before (reg i) (slotRow b j) ?_ 0 0 (by decide) (by decide)
  intro eq
  have e := congrArg Fin.val eq
  change i.val=16+b.val*(1+cells)+(j.val+1) at e
  have := i.isLt; omega

theorem register_count_before (i : Fin 15) (b : Fin banks) (cells : Nat) :
    before ((store banks cells).register i) (((store banks cells).bank b).count) := by
  refine segments_before (reg i) (header b cells) ?_ 0 12 (by decide) (by decide)
  intro eq
  have e := congrArg Fin.val eq
  change i.val=16+b.val*(1+cells)+0 at e
  have := i.isLt; omega

theorem count_slot_before (b : Fin banks) (i : Fin cells) :
    before (((store banks cells).bank b).count) (((store banks cells).bank b).slots i) := by
  refine segments_before (header b cells) (slotRow b i) ?_ 12 0 (by decide) (by decide)
  intro eq
  have e := congrArg Fin.val eq
  change 16+b.val*(1+cells)+0=16+b.val*(1+cells)+(i.val+1) at e; omega

theorem slots_before (b : Fin banks) (i j : Fin cells) (diff : i≠j) :
    before (((store banks cells).bank b).slots i) (((store banks cells).bank b).slots j) := by
  refine segments_before (slotRow b i) (slotRow b j) ?_ 0 0 (by decide) (by decide)
  intro eq
  have e := congrArg Fin.val eq
  change 16+b.val*(1+cells)+(i.val+1)=16+b.val*(1+cells)+(j.val+1) at e
  exact diff (Fin.ext (by omega))

private theorem reg_ne_header (r : Fin 15) (id : Fin banks) (cells : Nat) : reg r ≠ header id cells := by
  intro h; have eq := congrArg Fin.val h
  change r.val=16+id.val*(1+cells)+0 at eq; have := r.isLt; omega

private theorem header_ne_slot (id : Fin banks) (i : Fin cells) : header id cells ≠ slotRow id i := by
  intro h; have eq := congrArg Fin.val h
  change 16+id.val*(1+cells)+0=16+id.val*(1+cells)+(i.val+1) at eq; omega

private theorem in_row (r : Fin (rows banks cells)) (off : Nat) (h : off+n≤Width) (i : Fin n) :
    (segment r off h).pin i = (row r).pin ⟨off+i.val,by have := i.isLt; omega⟩ := by
  apply Fin.ext; change r.val*Width+off+i.val=r.val*Width+0+(off+i.val); omega

private theorem header_free (id : Fin banks) (cells : Nat) (i : Fin Width) (away : i.val<12 ∨ 76≤i.val) :
    let s := store banks cells
    let b := s.bank id
    let pin := (row (header id cells)).pin i
    (∀ r, (s.register r).localPin pin=none) ∧ b.count.localPin pin=none ∧ (∀ j, (b.slots j).localPin pin=none) := by
  refine ⟨fun r => segments_before (header id cells) (reg r) (Ne.symm (reg_ne_header r id cells)) 0 0 (by decide) (by decide) i,?_,
    fun j => segments_before (header id cells) (slotRow id j) (header_ne_slot id j) 0 0 (by decide) (by decide) i⟩
  change (segment (header id cells) 12 (show 12+64≤Width by decide)).localPin ((row (header id cells)).pin i) = none
  simp [segment,row,Layout.slice]; omega

/-- Header bits other than the count survive every register write or
bank mutation. Instruction bytes live in their own preceding row. -/
def unrelated (s : MachineStore n banks cells) (id : Fin banks) (j : Fin n) :=
  (∀ r, (s.register r).localPin j = none) ∧ (s.bank id).count.localPin j = none ∧
    ∀ i, ((s.bank id).slots i).localPin j = none

theorem present_free (id : Fin banks) (cells : Nat) :
    unrelated (store banks cells) id ((bank id cells).present) := header_free id cells _ (Or.inl (by decide))

theorem variable_free (id : Fin banks) (cells : Nat) :
    unrelated (store banks cells) id ((bank id cells).variableWidth) := header_free id cells _ (Or.inl (by decide))

theorem width_free (id : Fin banks) (cells : Nat) (i : Fin 10) :
    unrelated (store banks cells) id ((bank id cells).width i) := by
  change unrelated _ _ ((segment (header id cells) 2 (show 2+10≤Width by decide)).pin i)
  rw [in_row]; exact header_free id cells _ (Or.inl (by change 2+i.val<12; have := i.isLt; omega))

theorem capacity_free (id : Fin banks) (cells : Nat) (i : Fin 64) :
    unrelated (store banks cells) id ((bank id cells).capacity i) := by
  change unrelated _ _ ((segment (header id cells) 76 (show 76+64≤Width by decide)).pin i)
  rw [in_row]; exact header_free id cells _ (Or.inr (by change 76≤76+i.val; omega))

private theorem metadata_free (id : Fin banks) (cells : Nat) (start : Nat) (bound : start+w≤Width) (bit : Fin w) :
    unrelated (store banks cells) id ((segment (metadata banks cells) start bound).pin bit) := by
  refine ⟨fun r => segments_before (metadata banks cells) (reg r) ?_ start 0 bound (by decide) bit,
    segments_before (metadata banks cells) (header id cells) ?_ start 12 bound (by decide) bit,
    fun j => segments_before (metadata banks cells) (slotRow id j) ?_ start 0 bound (by decide) bit⟩
  · intro h; have e := congrArg Fin.val h; change 15=r.val at e; have := r.isLt; omega
  · intro h; have e := congrArg Fin.val h; change 15=16+id.val*(1+cells)+0 at e; omega
  · intro h; have e := congrArg Fin.val h; change 15=16+id.val*(1+cells)+(j.val+1) at e; omega

theorem instruction_free (id : Fin banks) (cells : Nat) (byte : Fin 16) (bit : Fin 8) :
    unrelated (store banks cells) id (instructionByte banks cells byte bit) :=
  metadata_free id cells _ _ bit

theorem ordinal_free (id : Fin banks) (cells : Nat) (bit : Fin 64) :
    unrelated (store banks cells) id ((ordinalLayout banks cells).pin bit) :=
  metadata_free id cells _ _ bit

theorem ordinal_flag_free (id : Fin banks) (cells : Nat) :
    unrelated (store banks cells) id (ordinalPresent banks cells) :=
  metadata_free id cells 0 (show 0+Width≤Width by decide) (⟨128,by decide⟩ : Fin Width)

theorem counter_free (id : Fin banks) (cells : Nat) (bit : Fin 129) :
    unrelated (store banks cells) id ((counterResult banks cells).pin bit) :=
  metadata_free id cells _ _ bit

end RegScript.NanoBase.OperandFrame.StoreFrame
