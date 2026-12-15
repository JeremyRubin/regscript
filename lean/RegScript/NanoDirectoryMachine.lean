import RegScript.NanoDirectoryFile
import RegScript.NanoDirectoryCompare
import RegScript.NanoDirectoryBank

namespace RegScript.NanoBase.DirectoryMachine
open Std.Tactic.BVDecide

/-- The first nine words are the input length, byte cursor, bank count,
arena end, two temporary ULEBs, routine count, main size and directory cost.
Bank entries hold offset/capacity/width/stride; routine entries hold start/size. -/
abbrev rows := 9+4*64+2*255
abbrev Row := Fin rows
def live : Row := 0
def position : Row := 1
def banks : Row := 2
def arena : Row := 3
private def code : Row := 4
private def slots : Row := 5
def routines : Row := 6
def mainSize : Row := 7
def charge : Row := 8
def bankRow (r : Fin 64) (field : Fin 4) : Row :=
  ⟨9+4*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩
def routineRow (r : Fin 255) (field : Fin 2) : Row :=
  ⟨9+4*64+2*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩

private def memory (cap : Nat) := 8*cap+32*rows
private def base (cap : Nat) := memory cap+57
private def data (cap : Nat) : Layout (8*cap) (base cap) := .slice 0 (by unfold base memory; omega)
private def register (cap : Nat) (r : Row) : Layout 32 (base cap) :=
  .slice (8*cap+32*r.val) (by have := r.isLt; unfold base memory; omega)
private def packet (cap : Nat) : Layout 56 (base cap) := .slice (memory cap) (by unfold base; omega)
private def zero (cap : Nat) : Fin (base cap) := ⟨memory cap+56,by unfold base; omega⟩

private theorem outside {m n a b w : Nat} (lhs : a+m ≤ w) (rhs : b+n ≤ w)
    (away : a+m≤b ∨ b+n≤a) (i : Fin n) :
    (Layout.slice a lhs).localPin ((Layout.slice b rhs).pin i) = none := by
  have := i.isLt
  simp [Layout.slice]; omega

def reader (cap : Nat) : DirectoryRead.Ports cap (base cap) where
  reader := ⟨data cap,packet cap,fun i => outside _ _ (Or.inr (by unfold memory; omega)) i⟩
  position := (register cap position).pin
  limit := (register cap live).pin
  zero := zero cap
  keepsPos i := outside (by unfold base; omega) _ (Or.inr (by have := position.isLt; unfold memory; omega)) i
  keepsLimit i := outside (by unfold base; omega) _ (Or.inr (by have := live.isLt; unfold memory; omega)) i
  keepsZero := by simp [packet,zero,Layout.slice]

private def arg (offset : Nat) : BVExpr 32 := .extract offset 32 (.var (w:=96) 0)
private def placeBank := DirectoryBank.encode (DirectoryBank.stage (arg 0) (arg 32) (arg 64))
private def diff := BVExpr.bin (arg 0) .add (.bin (.un .not (arg 32)) .add (.const 1))
private def add := BVExpr.bin (arg 0) .add (arg 32)
private def work := max (max (Circuit.wordProgram placeBank).size (Circuit.wordProgram DirectoryAdvance.expression).size)
  (max (Circuit.wordProgram diff).size (Circuit.wordProgram add).size)
def size (cap : Nat) := DirectoryRead.size (base cap)+work+193
private def host (cap : Nat) : Layout (DirectoryRead.size (base cap)) (size cap) :=
  .slice 0 (by unfold size; omega)
private def args (cap : Nat) : Layout (base cap) (size cap) := .slice 0 (by unfold size DirectoryRead.size; omega)
private def scratch (cap : Nat) (k : Nat) (h : k≤work) : Layout k (size cap) :=
  .slice (DirectoryRead.size (base cap)) (by unfold size; omega)
private def out (cap : Nat) (w : Nat) (h : w≤193) : Layout w (size cap) :=
  .slice (DirectoryRead.size (base cap)+work) (by unfold size; omega)

def words (cap : Nat) (r : Row) : Layout 32 (size cap) :=
  .slice (8*cap+32*r.val) (by have := r.isLt; unfold size base DirectoryRead.size memory; omega)
def bytes (cap : Nat) : Layout (8*cap) (size cap) :=
  .slice 0 (by unfold size DirectoryRead.size base memory; omega)
private def zeroPin (cap : Nat) := (args cap).pin (zero cap)

private def fieldValue (cap : Nat) (i : Fin 32) := (host cap).pin (DirectoryRead.numberPin (reader cap) i)
private def fieldEnd (cap : Nat) (i : Fin 32) := (host cap).pin
  ((DirectoryRead.cursor (base cap)).pin ⟨i.val,by have := i.isLt; omega⟩)

def field (cap : Nat) (dst : Row) : Body (size cap) :=
  .seq ((host cap).link (DirectoryRead.body (reader cap)))
    (.seq (DirectoryFile.copy (words cap dst) (fieldValue cap))
      (DirectoryFile.copy (words cap position) (fieldEnd cap)))

private def pins (cap : Nat) (r s t : Row) (i : Fin 96) : Fin (base cap) :=
  if h : i.val<32 then (register cap r).pin ⟨i.val,h⟩
  else if h : i.val<64 then (register cap s).pin ⟨i.val-32,by omega⟩
  else (register cap t).pin ⟨i.val-64,by have := i.isLt; omega⟩

private def word (cap : Nat) (e : BVExpr w) (wOK : w≤193) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) := PinnedWord.body (pins cap r s t) e (args cap) (scratch cap _ room) (out cap w wOK)

private def steps (xs : List (Body n)) := xs.foldr Body.seq .skip

structure Write (width : Nat) where
  row : Row
  offset : Nat
  fits : offset+32≤width

private def setBits (cap : Nat) (wOK : w≤193) (dst : Write w) : Body (size cap) :=
  DirectoryFile.copy (words cap dst.row) fun i => (out cap w wOK).pin
    ⟨dst.offset+i.val,by have := i.isLt; have := dst.fits; omega⟩

private def writes (cap : Nat) (wOK : w≤193) (ds : List (Write w)) := steps (ds.map (setBits cap wOK))

private def commit (cap : Nat) (e : BVExpr w) (wOK : w≤193) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) (valid : Option (Fin w)) (ds : List (Write w)) : Body (size cap) :=
  let write := writes cap wOK ds
  .seq (word cap e wOK room r s t) (valid.elim write (fun i => .branch ((out cap w wOK).pin i) write .reject))

private def descriptor (i : Fin 64) : List (Write 193) := [
  ⟨bankRow i 0,96,by decide⟩,⟨bankRow i 1,64,by decide⟩,⟨bankRow i 2,32,by decide⟩,
  ⟨bankRow i 3,0,by decide⟩,⟨arena,128,by decide⟩]

private def bank (cap : Nat) (i : Fin 64) := steps [
  field cap code,field cap slots,
  commit cap placeBank (by decide) (by unfold work; omega) arena code slots (some 192) (descriptor i)]

private def nonzero (pins : List (Fin n)) : Body n := pins.foldr (fun i k => .branch i .skip k) .reject
private def length (cap : Nat) (i : Fin 255) : Body (size cap) := .seq (field cap (routineRow i 1))
  (nonzero ((List.finRange 32).map (words cap (routineRow i 1)).pin))

private def span_ (cap : Nat) (i : Fin 255) := steps [
  DirectoryFile.copy (words cap (routineRow i 0)) (words cap position).pin,
  commit cap DirectoryAdvance.expression (by decide) (by unfold work; omega) position (routineRow i 1) live
    (some 32) [⟨position,0,by decide⟩]]

/-- Only one copy of each per-slot body is generated. The count
comparison is a most-significant-bit-first branch over a 32-bit word. -/
private def table (cap : Nat) (r : Row) (limit : Nat) (entry : Fin limit → Body (size cap)) : Body (size cap) :=
  let gt := fun k yes no => DirectoryCode.greater (words cap r).pin k yes no 32 (Nat.le_refl _)
  .seq (gt limit .reject .skip) (steps ((List.finRange limit).map fun i => gt i.val (entry i) .skip))

private def clear (cap : Nat) (r : Row) : Body (size cap) :=
  steps ((List.finRange 32).map fun i => .literal ((words cap r).pin i) false)

/-- Run after the authenticated header. The caller provides the selected
bytes, their live length, the first directory offset and the bank count. -/
def body (cap : Nat) : Body (size cap) :=
  let bankLimit := min (cap/2) 64
  let routineLimit := min cap 255
  steps [
  .literal (zeroPin cap) false, clear cap arena,
  table cap banks bankLimit (fun i => bank cap (i.castLE (Nat.min_le_right ..))), field cap routines,
  table cap routines routineLimit (fun i => length cap (i.castLE (Nat.min_le_right ..))),
  table cap routines routineLimit (fun i => span_ cap (i.castLE (Nat.min_le_right ..))),
  commit cap diff (by decide) (by unfold work; omega) live position live none [⟨mainSize,0,by decide⟩],
  commit cap add (by decide) (by unfold work; omega) banks routines live none [⟨charge,0,by decide⟩]]

private theorem regSep (cap : Nat) (r t : Row) (h : r≠t) (i : Fin 32) :
    (words cap r).localPin ((words cap t).pin i) = none := by
  have ne : r.val ≠ t.val := fun e => h (Fin.ext e)
  exact outside _ _ (by omega) i

def file (cap : Nat) : DirectoryFile.Ports cap rows (size cap) :=
  ⟨bytes cap,words cap,regSep cap, fun _ i => outside _ _ (Or.inr (by omega)) i⟩

def state (cap : Nat) (f : Frame (size cap)) := DirectoryFile.view (file cap) f

def ready (cap : Nat) (f : Frame (size cap)) := f (zeroPin cap) = false ∧ ((state cap f).word live).toNat ≤ cap

def readValue (s : DirectoryFile.State cap rows) :=
  let pos := (s.word position).toNat
  let n := (s.word live).toNat
  (ReleaseBatch.u32 ((s.bytes.toList.take n).drop pos)).map fun (v,rest) => (v,pos+(n-pos-rest.length))

private theorem argPin (cap : Nat) (i : Fin (base cap)) :
    (host cap).pin ((DirectoryRead.src _).pin i) = (args cap).pin i := by
  apply Fin.ext
  simp [host,DirectoryRead.src,args,Layout.slice]

private theorem dataPin (cap : Nat) (i : Fin (8*cap)) : (args cap).pin ((data cap).pin i) = (bytes cap).pin i := by
  apply Fin.ext
  simp [args,data,bytes,Layout.slice]

private theorem wordPin (cap : Nat) (r : Row) (i : Fin 32) :
    (args cap).pin ((register cap r).pin i) = (words cap r).pin i := by
  apply Fin.ext
  simp [args,register,words,Layout.slice]

private theorem wordValue (cap : Nat) (f : Frame (size cap)) (r : Row) :
    PinnedWord.value (register cap r).pin ((DirectoryRead.src _).get ((host cap).get f)) = (state cap f).word r := by
  apply congrArg CandidateProbe.bits
  funext i
  change f ((host cap).pin ((DirectoryRead.src _).pin ((register cap r).pin i))) = f ((words cap r).pin i)
  rw [argPin,wordPin]

private theorem encoded (cap : Nat) (f : Frame (size cap)) :
    DirectoryCursor.Encoded (reader cap).reader ((DirectoryRead.src _).get ((host cap).get f)) (state cap f).bytes := by
  intro i j
  change _ = ((Vector.ofFn fun i => CandidateProbe.octet f (DirectoryFile.dataPin (file cap) i))[i.val]).toBitVec.getLsbD j.val
  rw [Vector.getElem_ofFn,CandidateProbe.octet_at]
  change f ((host cap).pin ((DirectoryRead.src _).pin ((data cap).pin _))) = f ((bytes cap).pin _)
  rw [argPin,dataPin]

private theorem loaded (cap : Nat) (f : Frame (size cap)) (ok : ready cap f) :
    (run (DirectoryRead.body (reader cap)) ((host cap).get f)).map (DirectoryRead.observe (reader cap)) =
      readValue (state cap f) := by
  let arg := (DirectoryRead.src (base cap)).get ((host cap).get f)
  have z : arg (reader cap).zero = false := by
    change f ((host cap).pin ((DirectoryRead.src _).pin (zero cap))) = false
    rw [argPin]; exact ok.1
  have l : PinnedWord.value (reader cap).limit arg = (state cap f).word live := wordValue cap f live
  have p : PinnedWord.value (reader cap).position arg = (state cap f).word position := wordValue cap f position
  have enough : (PinnedWord.value (reader cap).limit arg).toNat ≤ cap := l ▸ ok.2
  have eq := DirectoryRead.body_eq _ _ _ (encoded cap f) z enough
  dsimp only at eq
  dsimp only [arg] at l p
  rw [l,p] at eq
  exact eq

private theorem observed (cap : Nat) (f : Frame (size cap)) (g : Frame (DirectoryRead.size (base cap)))
    (ran : run (DirectoryRead.body (reader cap)) ((host cap).get f)=some g) :
    state cap ((host cap).put f g) = state cap f ∧ ((host cap).put f g) (zeroPin cap)=f (zeroPin cap) := by
  have kept (j : Fin (base cap)) (sep : (packet cap).localPin j=none) :
      (host cap).put f g ((args cap).pin j) = f ((args cap).pin j) := by
    rw [←argPin]
    have value := congrFun ((host cap).get_put f g) ((DirectoryRead.src _).pin j)
    exact value.trans (DirectoryRead.preserves _ _ _ ran j sep)
  refine ⟨DirectoryFile.view_same (file cap) f _ ?_ ?_,kept (zero cap) (reader cap).keepsZero⟩
  · intro i
    change (host cap).put f g ((bytes cap).pin i) = f ((bytes cap).pin i)
    simpa only [dataPin] using kept ((data cap).pin i) ((reader cap).reader.disjoint i)
  · intro r i
    change (host cap).put f g ((words cap r).pin i) = f ((words cap r).pin i)
    simpa only [wordPin] using kept ((register cap r).pin i) (outside (by unfold base; omega) _ (Or.inr (by have := r.isLt; unfold memory; omega)) i)

private theorem offValue (cap : Nat) (r : Row) (i : Fin 32) :
    (words cap r).localPin (fieldValue cap i) = none := by
  have := r.isLt
  simp only [words,fieldValue,host,DirectoryRead.numberPin,DirectoryRead.src,reader,packet,Layout.slice,
    Nat.zero_add,memory]
  split
  · rename_i h; omega
  · rfl

private theorem offEnd (cap : Nat) (r : Row) (i : Fin 32) :
    (words cap r).localPin (fieldEnd cap i) = none := by
  have := r.isLt
  simp only [words,fieldEnd,host,DirectoryRead.cursor,Layout.slice,Nat.zero_add,base,memory]
  split
  · rename_i h; omega
  · rfl

private theorem offZero (cap : Nat) (r : Row) : (words cap r).localPin (zeroPin cap)=none := by
  have := r.isLt
  simp only [words,zeroPin,args,zero,Layout.slice,Nat.zero_add,memory]
  split
  · omega
  · rfl

private theorem pinWord (f : Frame 32) (x : Nat) (eq : ∀ i, f i = x.testBit i.val) :
    CandidateProbe.bits f = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [CandidateProbe.bits_at _ ⟨i,hi⟩,eq,BitVec.getLsbD_ofNat]
  simp [hi]

private theorem transfer (cap : Nat) (dst : Row) (f : Frame (size cap)) (g : Frame (DirectoryRead.size (base cap)))
    (ran : run (DirectoryRead.body (reader cap)) ((host cap).get f)=some g) :
    let mid := (host cap).put f g
    let (v,pos) := DirectoryRead.observe (reader cap) g
    ∃ last, run (.seq (DirectoryFile.copy (words cap dst) (fieldValue cap))
      (DirectoryFile.copy (words cap position) (fieldEnd cap))) mid = some last ∧
      state cap last = ((state cap f).set dst (BitVec.ofNat 32 v)).set position (BitVec.ofNat 32 pos) ∧
      last (zeroPin cap)=f (zeroPin cap) := by
  let mid := (host cap).put f g
  let x := fun i => mid (fieldValue cap i)
  let next := (words cap dst).put mid x
  let cursor := fun i => next (fieldEnd cap i)
  have same := observed cap f g ran
  have xval := pinWord x (DirectoryRead.observe (reader cap) g).1 fun i =>
    (congrFun ((host cap).get_put f g) _).trans (DirectoryRead.number_bit _ _ i)
  have end_ := pinWord cursor (DirectoryRead.observe (reader cap) g).2 fun i => by
    change (words cap dst).put mid x (fieldEnd cap i) = _
    rw [Layout.put,offEnd]
    exact (congrFun ((host cap).get_put f g) _).trans (DirectoryRead.cursor_bit _ _ i)
  refine ⟨(words cap position).put next cursor,?_,?_,?_⟩
  · rw [run,DirectoryFile.copy_eq _ _ _ (offValue cap dst),Option.bind_some,DirectoryFile.copy_eq _ _ _ (offEnd cap position)]
  · have first := DirectoryFile.view_put (file cap) mid dst x
    have second := DirectoryFile.view_put (file cap) next position cursor
    change state cap next = (state cap mid).set dst (CandidateProbe.bits x) at first
    change state cap ((words cap position).put next cursor) = (state cap next).set position (CandidateProbe.bits cursor) at second
    rw [first,same.1,xval,end_] at second
    exact second
  · simp only [Layout.put,offZero,next]
    exact same.2

private theorem relate {R : β → σ → Prop} (load : Option α) (read : α → γ) (expected : Option γ)
    (publish : α → Option β) (update : γ → σ)
    (agrees : load.map read = expected)
    (step : ∀ x, load=some x → ∃ y, publish x=some y ∧ R y (update (read x))) :
    Option.Rel R (load.bind publish) (expected.map update) := by
  rw [←agrees]
  cases h : load with
  | none => exact .none
  | some x => obtain ⟨y,done_,holds⟩ := step x h; rw [Option.bind_some,done_]; exact .some holds

def readOp (cap : Nat) (dst : Row) (notLimit : dst ≠ live) : DirectoryCode.Op (ready cap) (state cap) where
  body := field cap dst
  effect s := (readValue s).map fun (v,pos) => (s.set dst (BitVec.ofNat 32 v)).set position (BitVec.ofNat 32 pos)
  correct f ok := by
    rw [field,run,Layout.link_eq,Option.bind_map]
    apply relate _ _ _ _ _ (loaded cap f ok)
    intro g ran
    obtain ⟨last,published,stateEq,zeroEq⟩ := transfer cap dst f g ran
    refine ⟨last,published,⟨⟨zeroEq.trans ok.1,?_⟩,stateEq⟩⟩
    rw [stateEq]
    simpa only [DirectoryFile.State.set,show live≠position by decide,Ne.symm notLimit,if_false] using ok.2

private def argument (s : DirectoryFile.State cap rows) (a b c : Row) : BitVec 96 :=
  s.word c ++ (s.word b ++ s.word a)

private theorem argument_eq (cap : Nat) (f : Frame (size cap)) (a b c : Row) :
    PinnedWord.value (pins cap a b c) ((args cap).get f) = argument (state cap f) a b c := by
  have lane (r : Row) (i : Fin 32) : (args cap).get f ((register cap r).pin i) =
      ((state cap f).word r).getLsbD i.val := by
    change f ((args cap).pin ((register cap r).pin i)) = _
    rw [wordPin]
    exact (CandidateProbe.bits_at ((words cap r).get f) i).symm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [show (PinnedWord.value (pins cap a b c) ((args cap).get f)).getLsbD i =
    (args cap).get f (pins cap a b c ⟨i,hi⟩) from CandidateProbe.bits_at _ ⟨i,hi⟩]
  unfold argument
  rw [BitVec.getLsbD_append (x:=(state cap f).word c) (y:=((state cap f).word b ++ (state cap f).word a)),
    BitVec.getLsbD_append (x:=(state cap f).word b) (y:=(state cap f).word a)]
  change _ = if i<64 then (if i<32 then _ else _) else _
  by_cases lo : i<32
  · simp [pins,lo,show i<64 by omega,lane]
  · by_cases mid : i<64 <;> simp [pins,lo,mid,lane]

private theorem belowArgs (cap : Nat) (i : Fin (base cap)) {w : Nat} (bound : w≤193) :
    (out cap w bound).localPin ((args cap).pin i) = none :=
  outside _ _ (Or.inr (by unfold DirectoryRead.size; omega)) i

private theorem word_eq (cap : Nat) (e : BVExpr w) (wOK : w≤193) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) (f : Frame (size cap)) :
    ∃ g, run (word cap e wOK room r s t) f = some g ∧
      CandidateProbe.bits ((out cap w wOK).get g) = e.eval (.leaf ⟨argument (state cap f) r s t⟩) ∧
      state cap g=state cap f ∧ g (zeroPin cap)=f (zeroPin cap) := by
  have sep (i : Fin (base cap)) : (scratch cap _ room).localPin ((args cap).pin i) = none :=
    outside _ _ (Or.inr (by unfold DirectoryRead.size; omega)) i
  have apart (i : Fin (Circuit.wordProgram e).size) : (out cap w wOK).localPin ((scratch cap _ room).pin i) = none :=
    outside _ _ (Or.inr (by omega)) i
  obtain ⟨g,ran,value,keep⟩ := PinnedWord.body_eq (pins cap r s t) e _ _ _ f sep apart
  rw [argument_eq] at value
  have same (i : Fin (base cap)) : g ((args cap).pin i)=f ((args cap).pin i) :=
    keep _ (belowArgs cap i wOK) (sep i)
  refine ⟨g,ran,value,DirectoryFile.view_same (file cap) f g ?_ ?_,same (zero cap)⟩
  · intro i
    change g ((bytes cap).pin i)=f ((bytes cap).pin i)
    simpa only [dataPin] using same ((data cap).pin i)
  · intro r i
    change g ((words cap r).pin i)=f ((words cap r).pin i)
    simpa only [wordPin] using same ((register cap r).pin i)

def store (v : BitVec w) (s : DirectoryFile.State cap rows) (dst : Write w) :=
  s.set dst.row (v.extractLsb' dst.offset 32)

private theorem publish_eq (cap : Nat) (wOK : w≤193) (ds : List (Write w)) (f : Frame (size cap)) (v : BitVec w)
    (holds : CandidateProbe.bits ((out cap w wOK).get f) = v) :
    ∃ g, run (writes cap wOK ds) f=some g ∧ state cap g=ds.foldl (store v) (state cap f) ∧
      g (zeroPin cap)=f (zeroPin cap) := by
  induction ds generalizing f with
  | nil => exact ⟨f,rfl,rfl,rfl⟩
  | cons d ds ih =>
    let source := fun (i : Fin 32) => (out cap w wOK).pin ⟨d.offset+i.val,by have := i.isLt; have := d.fits; omega⟩
    let next := (words cap d.row).put f (fun j => f (source j))
    have apart (i : Fin w) : (words cap d.row).localPin ((out cap w wOK).pin i) = none :=
      outside _ _ (Or.inl (by have := d.row.isLt; unfold DirectoryRead.size base memory; omega)) i
    have eqOut : (out cap w wOK).get next = (out cap w wOK).get f := by
      funext i; simp [next,Layout.get,Layout.put,apart]
    have raw (i : Fin 32) : f (source i) = v.getLsbD (d.offset+i.val) := by
      rw [←holds]
      exact (CandidateProbe.bits_at ((out cap w wOK).get f) ⟨d.offset+i.val,by have := d.fits; have := i.isLt; omega⟩).symm
    have crop : CandidateProbe.bits (fun i => f (source i)) = v.extractLsb' d.offset 32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [CandidateProbe.bits_at _ ⟨i,hi⟩,raw,BitVec.getLsbD_extractLsb']
      simp [hi]
    have step : state cap next = store v (state cap f) d := by
      have first := DirectoryFile.view_put (file cap) f d.row (fun i => f (source i))
      rw [crop] at first
      exact first
    obtain ⟨g,ran,stateEq,zeroEq⟩ := ih next (eqOut ▸ holds)
    refine ⟨g,?_,?_,?_⟩
    · change (run (DirectoryFile.copy _ source) f).bind (run (writes cap wOK ds)) = some g
      rw [DirectoryFile.copy_eq _ _ _ (fun i => apart _),Option.bind_some]; exact ran
    · rw [stateEq,step,List.foldl_cons]
    · exact zeroEq.trans (by simp [next,Layout.put,offZero])

private theorem live_store (ds : List (Write w)) (safe : ∀ d ∈ ds, d.row≠live)
    (v : BitVec w) (s : DirectoryFile.State cap rows) :
    (ds.foldl (store v) s).word live = s.word live := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih (fun k hk => safe k (List.mem_cons_of_mem _ hk))]
    simp [store,DirectoryFile.State.set,Ne.symm (safe d List.mem_cons_self)]

def commitOp (cap : Nat) (e : BVExpr w) (wOK : w≤193) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) (flag : Option (Fin w)) (ds : List (Write w)) (safe : ∀ d ∈ ds, d.row≠live) :
    DirectoryCode.Op (ready cap) (state cap) where
  body := commit cap e wOK room r s t flag ds
  effect st :=
    let v := e.eval (.leaf ⟨argument st r s t⟩)
    if flag.all (fun i => v.getLsbD i.val) then some (ds.foldl (store v) st) else none
  correct f ok := by
    let v := e.eval (.leaf ⟨argument (state cap f) r s t⟩)
    obtain ⟨mid,ran,value,ctx,z⟩ := word_eq cap e wOK room r s t f
    have observe := publish_eq cap wOK ds mid v value
    obtain ⟨last,finish,record,zero⟩ := observe
    rw [ctx] at record
    have canRun : ready cap last := ⟨zero.trans (z.trans ok.1),by rw [record,live_store ds safe]; exact ok.2⟩
    rw [commit,run,ran,Option.bind_some]
    cases flag with
    | none =>
      change Option.Rel _ (run (writes cap wOK ds) mid) (some (ds.foldl (store v) (state cap f)))
      rw [finish]; exact .some ⟨canRun,record⟩
    | some i =>
      have bit : mid ((out cap w wOK).pin i) = v.getLsbD i.val := by
        change _ = (e.eval _).getLsbD i.val
        rw [←value]; exact (CandidateProbe.bits_at ((out cap w wOK).get mid) i).symm
      change Option.Rel _ (run (.branch _ _ _) mid) (if v.getLsbD i.val then some _ else none)
      rw [run,bit]
      cases v.getLsbD i.val with
      | false => exact .none
      | true => rw [if_pos rfl,finish]; exact .some ⟨canRun,record⟩

end RegScript.NanoBase.DirectoryMachine
