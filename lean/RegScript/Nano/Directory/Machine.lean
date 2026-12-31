import RegScript.Nano.Directory.File
import RegScript.Nano.Directory.Compare
import RegScript.Nano.Directory.Bank
import RegScript.Nano.Directory.Bindings
import RegScript.Nano.Directory.Signature
import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.DirectoryMachine
open Std.Tactic.BVDecide

/-- The first nine words are the input length, byte cursor, bank count,
arena end, two temporary ULEBs, routine count, main size and directory cost.
Bank entries hold offset/capacity/width/stride/cursors; routine entries hold start/size,
with arity and returned register mask in parallel columns. -/
abbrev rows := 9+5*64+4*255
abbrev Row := Fin rows
def live : Row := 0
def position : Row := 1
def banks : Row := 2
def arena : Row := 3
def code : Row := 4
def slots : Row := 5
def routines : Row := 6
def mainSize : Row := 7
def charge : Row := 8
def bankRow (r : Fin 64) (field : Fin 5) : Row :=
  ⟨9+5*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩
def routineRow (r : Fin 255) (field : Fin 2) : Row :=
  ⟨9+5*64+2*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩

def arityRow (r : Fin 255) : Row := ⟨839+r.val,by have := r.isLt; unfold rows; omega⟩
def returnsRow (r : Fin 255) : Row := ⟨1094+r.val,by have := r.isLt; unfold rows; omega⟩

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
private def signature := DirectorySignature.encode (DirectorySignature.stage (arg 0) (arg 32) (arg 64))
private def diff := BVExpr.bin (arg 0) .add (.bin (.un .not (arg 32)) .add (.const 1))
private def add := BVExpr.bin (arg 0) .add (arg 32)
private def work := max (max (Circuit.wordProgram placeBank).size (Circuit.wordProgram DirectoryAdvance.expression).size)
  (max (max (Circuit.wordProgram diff).size (Circuit.wordProgram add).size) (Circuit.wordProgram signature).size)
def size (cap : Nat) := DirectoryRead.size (base cap)+work+225
private def host (cap : Nat) : Layout (DirectoryRead.size (base cap)) (size cap) :=
  .slice 0 (by unfold size; omega)
private def args (cap : Nat) : Layout (base cap) (size cap) := .slice 0 (by unfold size DirectoryRead.size; omega)
private def scratch (cap : Nat) (k : Nat) (h : k≤work) : Layout k (size cap) :=
  .slice (DirectoryRead.size (base cap)) (by unfold size; omega)
private def out (cap : Nat) (w : Nat) (h : w≤225) : Layout w (size cap) :=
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

private def word (cap : Nat) (e : BVExpr w) (wOK : w≤225) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) := PinnedWord.body (pins cap r s t) e (args cap) (scratch cap _ room) (out cap w wOK)

private def steps (xs : List (Body n)) := xs.foldr Body.seq .skip

structure Write (width : Nat) where
  row : Row
  offset : Nat
  fits : offset+32≤width

private def setBits (cap : Nat) (wOK : w≤225) (dst : Write w) : Body (size cap) :=
  DirectoryFile.copy (words cap dst.row) fun i => (out cap w wOK).pin
    ⟨dst.offset+i.val,by have := i.isLt; have := dst.fits; omega⟩

private def writes (cap : Nat) (wOK : w≤225) (ds : List (Write w)) := steps (ds.map (setBits cap wOK))

private def commit (cap : Nat) (e : BVExpr w) (wOK : w≤225) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) (valid : Option (Fin w)) (ds : List (Write w)) : Body (size cap) :=
  let write := writes cap wOK ds
  .seq (word cap e wOK room r s t) (valid.elim write (fun i => .branch ((out cap w wOK).pin i) write .reject))

private def descriptor (i : Fin 64) : List (Write 225) := [
  ⟨bankRow i 0,96,by decide⟩,⟨bankRow i 1,64,by decide⟩,⟨bankRow i 2,32,by decide⟩,
  ⟨bankRow i 3,0,by decide⟩,⟨bankRow i 4,192,by decide⟩,⟨arena,128,by decide⟩]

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

private theorem belowArgs (cap : Nat) (i : Fin (base cap)) {w : Nat} (bound : w≤225) :
    (out cap w bound).localPin ((args cap).pin i) = none :=
  outside _ _ (Or.inr (by unfold DirectoryRead.size; omega)) i

private theorem word_eq (cap : Nat) (e : BVExpr w) (wOK : w≤225) (room : (Circuit.wordProgram e).size≤work)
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

private theorem publish_eq (cap : Nat) (wOK : w≤225) (ds : List (Write w)) (f : Frame (size cap)) (v : BitVec w)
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

def commitOp (cap : Nat) (e : BVExpr w) (wOK : w≤225) (room : (Circuit.wordProgram e).size≤work)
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

private abbrev Op (cap : Nat) := DirectoryCode.Op (ready cap) (state cap)

def listed (s : DirectoryFile.State cap rows) : List ReleaseDirectory.Bank :=
  ((List.finRange 64).take (s.word banks).toNat).map fun i =>
    ⟨(s.word (bankRow i 0)).toNat,(s.word (bankRow i 1)).toNat,(s.word (bankRow i 2)).toNat,
      (s.word (bankRow i 3)).toNat,(s.word (bankRow i 4)).toNat⟩

def checkCursors (s : DirectoryFile.State cap rows) : Option (DirectoryFile.State cap rows) :=
  if (s.word banks).toNat ≤ 64 ∧ ((listed s).map ReleaseDirectory.Bank.cursorCount).sum ≤ 255
  then some s else none

private def checkOp (cap : Nat) : Op cap where
  body := DirectoryCode.greater (words cap banks).pin 64 .reject
    (DirectoryBindings.check (words cap banks).pin (fun i => (words cap (bankRow i 4)).pin)) 32 (Nat.le_refl _)
  effect := checkCursors
  correct f ok := by
    let s := state cap f
    have n : (PinnedWord.value (words cap banks).pin f).toNat = (s.word banks).toNat := rfl
    rw [DirectoryCode.greater_word _ _ (by decide),n]
    by_cases many : 64 < (s.word banks).toNat
    · rw [if_pos many,checkCursors,if_neg (fun h => Nat.not_le_of_gt many h.1)]
      exact .none
    rw [if_neg many]
    have fit := Nat.le_of_not_gt many
    have length : (listed s).length=(s.word banks).toNat := by simp [listed,fit]
    have count (i : Fin 64) (b : ReleaseDirectory.Bank) (eq : (listed s)[i.val]?=some b) :
        (PinnedWord.value (words cap (bankRow i 4)).pin f).toNat=b.cursorCount := by
      have inside : i.val < (s.word banks).toNat :=
        length ▸ (List.getElem?_eq_some_iff.mp eq).choose
      simp [listed,inside] at eq
      subst b
      rfl
    rw [DirectoryBindings.check_eq _ _ _ (listed s) (by omega) (n.trans length.symm) count,checkCursors]
    simp only [←show s=state cap f from rfl,fit,true_and]
    split
    · exact .some ⟨ok,rfl⟩
    · exact .none

private def movement (cap : Nat) (src dst : Row) (apart : dst≠src) (safe : dst≠live) : Op cap where
  body := DirectoryFile.copy (words cap dst) (words cap src).pin
  effect s := some (s.set dst (s.word src))
  correct f ok := by
    rw [DirectoryFile.copy_eq _ _ _ (regSep cap dst src apart)]
    let next := (words cap dst).put f ((words cap src).get f)
    have eq : state cap next = (state cap f).set dst ((state cap f).word src) :=
      DirectoryFile.view_put (file cap) f dst ((words cap src).get f)
    refine .some ⟨⟨?_,?_⟩,eq⟩
    · exact (show next (zeroPin cap)=f (zeroPin cap) by simp [next,Layout.put,offZero]).trans ok.1
    · change ((state cap next).word live).toNat≤cap
      rw [eq]; simpa only [DirectoryFile.State.set,Ne.symm safe,if_false] using ok.2

private def clearOp (cap : Nat) (r : Row) (safe : r≠live) : Op cap where
  body := (words cap r).link (Product.constant (fun _ => false))
  effect s := some (s.set r 0)
  correct f ok := by
    rw [Layout.link_eq,Product.constant_eq,Option.map_some]
    let next := (words cap r).put f (fun _ => false)
    have zeros : CandidateProbe.bits (fun _ : Fin 32 => false) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi; rw [CandidateProbe.bits_at _ ⟨i,hi⟩]; simp
    have eq : state cap next=(state cap f).set r 0 := zeros ▸ DirectoryFile.view_put (file cap) f r (fun _ => false)
    refine .some ⟨⟨?_,?_⟩,eq⟩
    · exact (show next (zeroPin cap)=f (zeroPin cap) by simp [next,Layout.put,offZero]).trans ok.1
    · change ((state cap next).word live).toNat ≤ cap
      rw [eq]; simpa only [DirectoryFile.State.set,Ne.symm safe,if_false] using ok.2

private def choose (cap : Nat) (r : Row) (limit : Nat) (fit : limit<2^32) (yes no : Op cap) : Op cap :=
  DirectoryCode.whenGreater (words cap r).pin limit fit (fun s => s.word r) (fun _ => rfl) yes no

private def tableOp (cap : Nat) (r : Row) (limit : Nat) (fit : limit<2^32) (entry : Fin limit → Op cap) : Op cap :=
  let pass := DirectoryCode.skip (ready cap) (state cap)
  let reject := DirectoryCode.fail (ready cap) (state cap)
  DirectoryCode.seq (choose cap r limit fit reject pass) (DirectoryCode.list
    ((List.finRange limit).map fun i => choose cap r i.val (by have := i.isLt; omega) (entry i) pass))

private theorem bankSafe (i : Fin 64) (d : Write 225) (h : d ∈ descriptor i) : d.row ≠ live := by
  simp only [descriptor,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals intro equal; have := congrArg Fin.val equal; simp [bankRow,live,arena] at this

private def relabel (p : Op cap) (effect : DirectoryFile.State cap rows → Option (DirectoryFile.State cap rows))
    (same : ∀ s, p.effect s = effect s) : Op cap :=
  {p with effect,correct := fun f ok => same (state cap f) ▸ p.correct f ok}

def setNat (st : DirectoryFile.State cap rows) (r : Row) (n : Nat) := st.set r (BitVec.ofNat 32 n)

def putBank (i : Fin 64) (st : DirectoryFile.State cap rows) (b : ReleaseDirectory.Bank) (endPos : Nat) :=
  setNat (setNat (setNat (setNat (setNat (setNat st (bankRow i 0) b.offset) (bankRow i 1) b.capacity)
    (bankRow i 2) b.widthWord) (bankRow i 3) b.stride) (bankRow i 4) b.cursorCount) arena endPos

private def setup (st : DirectoryFile.State cap rows) (a b c : Row) : BVExpr.Assignment :=
  .leaf ⟨argument st a b c⟩

private theorem fields_eq (st : DirectoryFile.State cap rows) (a b c : Row) :
    (arg 0).eval (setup st a b c)=st.word a ∧ (arg 32).eval (setup st a b c)=st.word b ∧
      (arg 64).eval (setup st a b c)=st.word c := by
  let x := st.word a; let y := st.word b; let z := st.word c
  change ((z ++ (y ++ x)).extractLsb' 0 32 = x) ∧ ((z ++ (y ++ x)).extractLsb' 32 32 = y) ∧
    ((z ++ (y ++ x)).extractLsb' 64 32=z)
  bv_normalize

private theorem publishBank (st : DirectoryFile.State cap rows) (i : Fin 64) (v : BitVec 225) :
    (if v.getLsbD 224 then some ((descriptor i).foldl (store v) st) else none) =
      (DirectoryBank.decode v).map (fun (b,endPos) => putBank i st b endPos) := by
  have crop : (v.extractLsb' 128 64).setWidth 32 = v.extractLsb' 128 32 := by
    apply BitVec.toNat_inj.mp
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
    omega
  cases high : v.getLsbD 224
  · simp only [DirectoryBank.decode,high,Bool.false_eq_true,if_false,Option.map_none]
  · simp only [DirectoryBank.decode,high,if_true,Option.map_some,descriptor,List.foldl_cons,List.foldl_nil,
      store,putBank,setNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,crop]

def placeEffect (i : Fin 64) (st : DirectoryFile.State cap rows) :=
  (ReleaseDirectory.place (st.word arena).toNat (st.word code).toNat (st.word slots).toNat).map
    fun b => putBank i st b (b.offset+b.capacity*b.stride)

private theorem decodedBank (st : DirectoryFile.State cap rows) :
    DirectoryBank.decode (placeBank.eval (setup st arena code slots)) =
      (ReleaseDirectory.place (st.word arena).toNat (st.word code).toNat (st.word slots).toNat).map
        fun b => (b,b.offset+b.capacity*b.stride) := by
  let a := setup st arena code slots
  have decoded := DirectoryBank.decode_encode a (DirectoryBank.stage (arg 0) (arg 32) (arg 64))
  have release := DirectoryBank.stage_eq a (arg 0) (arg 32) (arg 64)
  obtain ⟨x,y,z⟩ := fields_eq st arena code slots
  change (arg 0).eval a = _ at x
  change (arg 32).eval a = _ at y
  change (arg 64).eval a = _ at z
  let number (u c k : Nat) : Option (ReleaseDirectory.Bank × Nat) := (ReleaseDirectory.place u c k).map
    fun b => (b,b.offset+b.capacity*b.stride)
  have triple : ((arg 0).eval a,(arg 32).eval a,(arg 64).eval a) = (st.word arena,st.word code,st.word slots) := by rw [x,y,z]
  have rhs := congrArg (fun (q : BitVec 32 × BitVec 32 × BitVec 32) => number q.1.toNat q.2.1.toNat q.2.2.toNat)
    triple
  exact decoded.trans (release.trans rhs)

private theorem placeWords (st : DirectoryFile.State cap rows) (i : Fin 64) :
    let v := placeBank.eval (setup st arena code slots)
    (if v.getLsbD 224 then some ((descriptor i).foldl (store v) st) else none) = placeEffect i st := by
  let v := placeBank.eval (setup st arena code slots)
  let addBank := fun (q : ReleaseDirectory.Bank × Nat) => putBank i st q.1 q.2
  have converted := congrArg (Option.map addBank) (decodedBank st)
  exact (publishBank st i v).trans (converted.trans (by rw [Option.map_map]; rfl))

private theorem flagged (cap : Nat) (e : BVExpr w) (wOK : w≤225) (room : (Circuit.wordProgram e).size≤work)
    (a b c : Row) (flag : Fin w) (writes : List (Write w)) (safe : ∀ d ∈ writes, d.row≠live) (s : DirectoryFile.State cap rows) :
    (commitOp cap e wOK room a b c (some flag) writes safe).effect s =
      let v := e.eval (setup s a b c)
      if v.getLsbD flag.val then some (writes.foldl (store v) s) else none := rfl

private theorem bankRoom : (Circuit.wordProgram placeBank).size≤work :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def placeOp (cap : Nat) (i : Fin 64) : Op cap :=
  relabel (commitOp cap placeBank (by decide) bankRoom arena code slots (some 224) (descriptor i) (bankSafe i))
    (placeEffect i) (fun st => (flagged cap placeBank (by decide) bankRoom arena code slots 224 (descriptor i) (bankSafe i) st).trans
      (placeWords st i))

def fieldStep (r : Row) (st : DirectoryFile.State cap rows) :=
  (readValue st).map fun (v,next) => setNat (setNat st r v) position next

def bankStep (i : Fin 64) (st : DirectoryFile.State cap rows) := do
  let st ← fieldStep code st
  let st ← fieldStep slots st
  placeEffect i st

private def bankOp (cap : Nat) (i : Fin 64) := DirectoryCode.list [
  readOp cap code (by decide),readOp cap slots (by decide),placeOp cap i]

private theorem bindSome (x : Option α) : x.bind some=x := by cases x <;> rfl

private theorem bankStep_eq (i : Fin 64) (st : DirectoryFile.State cap rows) :
    (bankOp cap i).effect st = bankStep i st := by
  change (fieldStep code st).bind (fun a => (fieldStep slots a).bind (fun b => (placeEffect i b).bind some)) = _
  simp only [bindSome,bankStep,bind]

private theorem routineSafe (i : Fin 255) (b : Fin 2) : routineRow i b ≠ live := by
  intro eq; have := congrArg Fin.val eq; simp [routineRow,live] at this


def advanceEffect (i : Fin 255) (st : DirectoryFile.State cap rows) :=
  let next := (st.word position).toNat+(st.word (routineRow i 1)).toNat
  if next ≤ (st.word live).toNat then some (setNat st position next) else none

private theorem cursorOut (st : DirectoryFile.State cap rows) (v : BitVec 33) :
    (if v.getLsbD 32 then some (st.set position (v.extractLsb' 0 32)) else none) =
      (DirectoryAdvance.observe v).map (setNat st position) := by
  unfold DirectoryAdvance.observe
  cases ok : v.getLsbD 32
  · simp only [Bool.false_eq_true,if_false,Option.map_none]
  · simp only [if_true,Option.map_some,setNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem advanceWords (i : Fin 255) (st : DirectoryFile.State cap rows) :
    let v := DirectoryAdvance.expression.eval (setup st position (routineRow i 1) live)
    (if v.getLsbD 32 then some (st.set position (v.extractLsb' 0 32)) else none) = advanceEffect i st := by
  let a := setup st position (routineRow i 1) live
  let v := DirectoryAdvance.expression.eval a
  let test := fun (input : BitVec 32 × BitVec 32 × BitVec 32) =>
    if input.1.toNat+input.2.1.toNat ≤ input.2.2.toNat then some (input.1.toNat+input.2.1.toNat) else none
  obtain ⟨x,y,z⟩ := fields_eq st position (routineRow i 1) live
  change (arg 0).eval a = _ at x
  change (arg 32).eval a = _ at y
  change (arg 64).eval a = _ at z
  have triple : ((arg 0).eval a,(arg 32).eval a,(arg 64).eval a) = (st.word position,st.word (routineRow i 1),st.word live) := by rw [x,y,z]
  have checked : DirectoryAdvance.observe v = test (st.word position,st.word (routineRow i 1),st.word live) :=
    (DirectoryAdvance.stage_eq (arg 0) (arg 32) (arg 64) a).trans (congrArg test triple)
  apply (cursorOut st v).trans
  apply (congrArg (Option.map (setNat st position)) checked).trans
  dsimp only [test,advanceEffect]
  by_cases h : (st.word position).toNat+(st.word (routineRow i 1)).toNat ≤ (st.word live).toNat
  · simp only [h,if_true,Option.map_some]
  · simp only [h,if_false,Option.map_none]

private theorem advanceRoom : (Circuit.wordProgram DirectoryAdvance.expression).size≤work :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

private def advanceOp (cap : Nat) (i : Fin 255) : Op cap :=
  let ds : List (Write 33) := [⟨position,0,by decide⟩]
  have safe : ∀ d ∈ ds, d.row ≠ live := by
    intro d h; simp only [ds,List.mem_singleton] at h; subst d; decide
  relabel (commitOp cap DirectoryAdvance.expression (by decide) advanceRoom position (routineRow i 1) live (some 32) ds safe)
    (advanceEffect i) (fun st => (flagged cap DirectoryAdvance.expression (by decide) advanceRoom position (routineRow i 1) live 32 ds safe st).trans
      (advanceWords i st))

private def freshSpanOp (cap : Nat) (i : Fin 255) := DirectoryCode.seq
  (movement cap position (routineRow i 0) (by intro h; have := congrArg Fin.val h; simp [routineRow,position] at this; omega) (routineSafe i 0))
  (advanceOp cap i)

private def copyField (cap : Nat) (i j : Fin 255) (distinct : i.val ≠ j.val) (c : Fin 2) :=
  movement cap (routineRow j c) (routineRow i c) (by
    intro eq
    have h := congrArg Fin.val eq
    change 9+5*64+2*i.val+c.val=9+5*64+2*j.val+c.val at h
    omega) (routineSafe i c)

private def aliasOp (cap : Nat) (i : Fin 255) : Op cap :=
  if h : i.val=0 then DirectoryCode.fail _ _ else
    let j : Fin 255 := ⟨i.val-1,by have := i.isLt; omega⟩
    let diff : i.val≠j.val := by dsimp [j]; omega
    DirectoryCode.seq (copyField cap i j diff 0) (copyField cap i j diff 1)

private def spanOp (cap : Nat) (i : Fin 255) :=
  choose cap (routineRow i 1) 0 (by decide) (freshSpanOp cap i) (aliasOp cap i)

private def u32Op (cap : Nat) (e : BVExpr 32) (room : (Circuit.wordProgram e).size≤work)
    (a b dst : Row) (safe : dst≠live) :=
  commitOp cap e (by decide) room a b live none [⟨dst,0,by decide⟩]
    (by intro d h; simp only [List.mem_singleton] at h; subst d; exact safe)


def spanStep (i : Fin 255) (st : DirectoryFile.State cap rows) :=
  (spanOp cap i).effect st

theorem spanStep_eq (i : Fin 255) (s : DirectoryFile.State cap rows) :
    spanStep i s =
      if 0 < (s.word (routineRow i 1)).toNat then
        advanceEffect i (s.set (routineRow i 0) (s.word position))
      else if i.val=0 then none else
        let j : Fin 255 := ⟨i.val-1,by have := i.isLt; omega⟩
        let t := s.set (routineRow i 0) (s.word (routineRow j 0))
        some (t.set (routineRow i 1) (t.word (routineRow j 1))) := by
  change (if _ then _ else (aliasOp cap i).effect s) = _
  split
  · rfl
  · unfold aliasOp
    split <;> rfl

def counted (r : Row) (limit : Nat) (step : Fin limit → DirectoryFile.State cap rows →
    Option (DirectoryFile.State cap rows)) (st : DirectoryFile.State cap rows) :=
  if limit < (st.word r).toNat then none else
    (List.finRange limit).foldlM (fun s i => if i.val < (s.word r).toNat then step i s else some s) st

private theorem counted_eq (r : Row) (limit : Nat) (fit : limit<2^32) (entry : Fin limit → Op cap)
    (step : Fin limit → DirectoryFile.State cap rows → Option (DirectoryFile.State cap rows))
    (one : ∀ i s, (entry i).effect s = step i s) (st : DirectoryFile.State cap rows) :
    (tableOp cap r limit fit entry).effect st = counted r limit step st := by
  unfold tableOp
  change (if limit < (st.word r).toNat then none else some st).bind _ = _
  by_cases over : limit < (st.word r).toNat
  · simp only [counted,over,if_true,Option.bind_none]
  · simp only [counted,over,if_false,Option.bind_some,DirectoryCode.list_eq,List.foldlM_map]
    apply congrArg (fun f => (List.finRange limit).foldlM f st)
    funext s i
    change (if _ then (entry i).effect s else some s) = _
    rw [one]

private theorem u32Op_eq (e : BVExpr 32) (room : (Circuit.wordProgram e).size≤work)
    (a b dst : Row) (safe : dst≠live) (st : DirectoryFile.State cap rows) :
    (u32Op cap e room a b dst safe).effect st = some (st.set dst (e.eval (setup st a b live))) := by
  change some (st.set dst ((e.eval _).extractLsb' 0 32)) = _
  have ident (v : BitVec 32) : v.extractLsb' 0 32 = v := by bv_normalize
  rw [ident]; rfl

/-- Select the extension bytes in the physical source, zero-extending at
the end of storage. The signature circuit checks the *live* byte count. -/
private def lane (cap pos : Nat) (j : Fin 32) : Source (8*cap) :=
  if h : j.val<24 ∧ pos+j.val/8 < cap then
    .pin ⟨8*(pos+j.val/8)+j.val%8,by omega⟩
  else .literal false

private theorem window_pin (bs : List UInt8) (j : Fin 32) :
    (DirectorySignature.window bs).getLsbD j.val =
    if j.val<24 then (bs[j.val/8]?.getD 0).toBitVec.getLsbD (j.val%8) else false := by
  have := j.isLt
  unfold DirectorySignature.window
  rw [BitVec.getLsbD_append]
  simp only [BitVec.getLsbD_append]
  by_cases a : j.val<8
  · simp [a,show j.val<24 by omega,Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a]
  by_cases b : j.val<16
  · simp [a,show j.val<24 by omega,show j.val-8<8 by omega,show j.val/8=1 by omega,show j.val%8=j.val-8 by omega]
  by_cases c : j.val<24
  · simp [a,c,show ¬j.val-8<8 by omega,show j.val-8-8<8 by omega,show j.val/8=2 by omega,
      show j.val%8=j.val-8-8 by omega]
  · simp [a,c,show ¬j.val-8<8 by omega,show ¬j.val-8-8<8 by omega]

private theorem gathered (cap pos : Nat) (f : Frame (size cap)) :
    CandidateProbe.bits (fun i => (lane cap pos i).read ((bytes cap).get f)) =
      DirectorySignature.window ((state cap f).bytes.toList.drop pos) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j h
  let i : Fin 32 := ⟨j,h⟩
  rw [show (CandidateProbe.bits _).getLsbD j = _ from CandidateProbe.bits_at
    (fun k => (lane cap pos k).read ((bytes cap).get f)) i,window_pin _ i]
  by_cases raw : i.val<24
  · by_cases avail : pos+i.val/8<cap
    · let row := (⟨pos+i.val/8,avail⟩ : Fin cap)
      let bit := (⟨i.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)
      have same : (state cap f).bytes[row.val].toBitVec.getLsbD bit.val =
          f (DirectoryFile.dataPin (file cap) row bit) := by
        simp only [state,DirectoryFile.view,Vector.getElem_ofFn,CandidateProbe.octet_at]
      simp [lane,List.getElem?_drop,raw,avail,Source.read]
      exact same.symm
    · simp [lane,List.getElem?_drop,raw,avail,Source.read]
  · simp [lane,raw,Source.read]

def look (s : DirectoryFile.State cap rows) (dst : Row) :=
  let pos := (s.word position).toNat
  if pos<cap+1 then some (s.set dst (DirectorySignature.window (s.bytes.toList.drop pos))) else none

private def lookOp (cap : Nat) (dst : Row) (safe : dst≠live) : Op cap where
  body := Compile.selectRows (cap+1)
    (fun p => (bytes cap).load (words cap dst) (lane cap p) (List.finRange 32))
    ((List.finRange 32).reverse.map (words cap position).pin) 0
  effect s := look s dst
  correct f ok := by
    rw [Compile.selectRows_eq,DirectoryBindings.word_address]
    let pos := ((state cap f).word position).toNat
    change Option.Rel _ (if pos < cap+1 then _ else _) _
    by_cases fit : pos<cap+1
    · rw [if_pos fit,Layout.load_all (bytes cap) (words cap dst) ((file cap).offData dst)]
      let v := fun i => (lane cap pos i).read ((bytes cap).get f)
      let next := (words cap dst).put f v
      have eq : state cap next = (state cap f).set dst (CandidateProbe.bits v) :=
        DirectoryFile.view_put (file cap) f dst v
      simp only [look,show ((state cap f).word position).toNat=pos from rfl,if_pos fit,←gathered]
      refine .some ⟨⟨?_,?_⟩,eq⟩
      · exact (show next (zeroPin cap)=f (zeroPin cap) by simp [next,Layout.put,offZero]).trans ok.1
      · change ((state cap next).word live).toNat≤cap
        rw [eq]; simpa only [DirectoryFile.State.set,Ne.symm safe,if_false] using ok.2
    · simp only [look,show ((state cap f).word position).toNat=pos from rfl,if_neg fit]
      exact .none

private def writesFor (i : Fin 255) : List (Write 129) :=
  [⟨routineRow i 1,64,by decide⟩,⟨arityRow i,32,by decide⟩,
   ⟨returnsRow i,0,by decide⟩,⟨routineRow i 0,96,by decide⟩]

def putSignature (i : Fin 255) (st : DirectoryFile.State cap rows) (d : ReleaseDirectory.Descriptor) (extra : Nat) :=
  setNat (setNat (setNat (setNat st (routineRow i 1) d.size) (arityRow i) d.arity)
    (returnsRow i) d.returns) (routineRow i 0) extra

def signatureEffect (i : Fin 255) (st : DirectoryFile.State cap rows) :=
  (DirectorySignature.parse (st.word (routineRow i 1)).toNat (st.word (arityRow i)).toNat
    (st.word (returnsRow i)).toNat).map fun (d,n) => putSignature i st d n

private theorem signatureWords (st : DirectoryFile.State cap rows) (i : Fin 255) :
    let v := signature.eval (setup st (routineRow i 1) (arityRow i) (returnsRow i))
    (if v.getLsbD 128 then some ((writesFor i).foldl (store v) st) else none) = signatureEffect i st := by
  let a := setup st (routineRow i 1) (arityRow i) (returnsRow i)
  have decoded := (DirectorySignature.decode_encode a (DirectorySignature.stage (arg 0) (arg 32) (arg 64))).trans
    (DirectorySignature.stage_eq a (arg 0) (arg 32) (arg 64))
  obtain ⟨x,y,z⟩ := fields_eq st (routineRow i 1) (arityRow i) (returnsRow i)
  change (arg 0).eval a = _ at x
  change (arg 32).eval a = _ at y
  change (arg 64).eval a = _ at z
  rw [x,y,z] at decoded
  unfold signatureEffect
  rw [←decoded]
  have formula (u : BitVec 129) :
      (if u.getLsbD 128 then some ((writesFor i).foldl (store u) st) else none) =
      (DirectorySignature.decode u).map fun (d,n) => putSignature i st d n := by
    cases high : u.getLsbD 128
    · simp only [DirectorySignature.decode,high,Bool.false_eq_true,if_false,Option.map_none]
    · simp only [DirectorySignature.decode,high,if_true,Option.map_some,writesFor,List.foldl_cons,List.foldl_nil,
        store,putSignature,setNat,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact formula _

private theorem aritySafe (i : Fin 255) : arityRow i ≠ live := by
  intro eq; have := congrArg Fin.val eq; simp [arityRow,live] at this
private theorem returnsSafe (i : Fin 255) : returnsRow i ≠ live := by
  intro eq; have := congrArg Fin.val eq; simp [returnsRow,live] at this

private def signatureOp (cap : Nat) (i : Fin 255) : Op cap :=
  have room : (Circuit.wordProgram signature).size≤work := by unfold work; omega
  have safe : ∀ d∈writesFor i, d.row≠live := by
    intro d h
    simp only [writesFor,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact routineSafe _ _
    · exact aritySafe _
    · exact returnsSafe _
    · exact routineSafe _ _
  relabel (commitOp cap signature (by decide) room (routineRow i 1) (arityRow i) (returnsRow i)
    (some 128) (writesFor i) safe) (signatureEffect i)
    (fun st => (flagged cap signature (by decide) room (routineRow i 1) (arityRow i) (returnsRow i) 128
      (writesFor i) safe st).trans (signatureWords st i))

private def lengthOp (cap : Nat) (i : Fin 255) : Op cap :=
  DirectoryCode.list [readOp cap (routineRow i 1) (routineSafe i 1),lookOp cap (arityRow i) (aritySafe i),
    u32Op cap diff (by unfold work; omega) live position (returnsRow i) (returnsSafe i),signatureOp cap i,
    u32Op cap add (by unfold work; omega) position (routineRow i 0) position (by decide)]

def sizeStep (i : Fin 255) (s : DirectoryFile.State cap rows) := do
  let s ← fieldStep (routineRow i 1) s
  let s ← look s (arityRow i)
  let s ← signatureEffect i (s.set (returnsRow i) (s.word live-s.word position))
  return s.set position (s.word position+s.word (routineRow i 0))

private theorem lengthOp_eq (i : Fin 255) (s : DirectoryFile.State cap rows) :
    (lengthOp cap i).effect s = sizeStep i s := by
  simp only [lengthOp,DirectoryCode.list,List.foldr_cons,List.foldr_nil,DirectoryCode.seq,DirectoryCode.skip,
    u32Op_eq,Option.bind_some]
  apply congrArg ((fieldStep (routineRow i 1) s).bind)
  funext t
  apply congrArg ((look t (arityRow i)).bind)
  funext u
  obtain ⟨x,y,_⟩ := fields_eq u live position live
  have sub : diff.eval (setup u live position live) = u.word live-u.word position := by
    simp only [diff,BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_un,BVUnOp.eval_not,BVExpr.eval_const,x,y]
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
  rw [sub]
  apply congrArg ((signatureEffect i (u.set (returnsRow i) (u.word live-u.word position))).bind)
  funext v
  obtain ⟨a,b,_⟩ := fields_eq v position (routineRow i 0) live
  simp only [add,BVExpr.eval_bin,BVBinOp.eval_add,a,b,pure]

def finish (st : DirectoryFile.State cap rows) :=
  (st.set mainSize (st.word live-st.word position)).set charge (st.word banks+st.word routines)

private theorem finalWords (st : DirectoryFile.State cap rows) :
    ((u32Op cap diff (by unfold work; omega) live position mainSize (by decide)).effect st).bind (fun s =>
      (u32Op cap add (by unfold work; omega) banks routines charge (by decide)).effect s) = some (finish st) := by
  rw [u32Op_eq,Option.bind_some,u32Op_eq]
  obtain ⟨x,y,_⟩ := fields_eq st live position live
  have subtract : diff.eval (setup st live position live) = st.word live-st.word position := by
    simp only [diff,BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_un,BVUnOp.eval_not,BVExpr.eval_const,x,y]
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
  rw [subtract]
  let s := st.set mainSize (st.word live-st.word position)
  obtain ⟨a,b,_⟩ := fields_eq s banks routines live
  have sum_ : add.eval (setup s banks routines live)=s.word banks+s.word routines := by
    simp only [add,BVExpr.eval_bin,BVBinOp.eval_add,a,b]
  change some (s.set charge (add.eval (setup s banks routines live))) = _
  rw [sum_]
  rfl

def parseRows (st : DirectoryFile.State cap rows) := do
  let s ← counted banks (min (cap/2) 64) (fun i => bankStep (i.castLE (Nat.min_le_right ..))) (st.set arena 0)
  let s ← checkCursors s
  let s ← counted routines (min cap 255) (fun i => sizeStep (i.castLE (Nat.min_le_right ..))) s
  let s ← counted routines (min cap 255) (fun i => spanStep (i.castLE (Nat.min_le_right ..))) s
  return finish s

/-- Execute after the authenticated header. All stages have a refinement
proof over the same byte vector and persistent 32-bit registers. -/
def directoryOp (cap : Nat) : Op cap :=
  let bl := min (cap/2) 64
  let rl := min cap 255
  DirectoryCode.list [clearOp cap arena (by decide),
    tableOp cap banks bl (by dsimp [bl];omega) (fun i => bankOp cap (i.castLE (Nat.min_le_right ..))),
    checkOp cap,
    tableOp cap routines rl (by dsimp [rl];omega) (fun i => lengthOp cap (i.castLE (Nat.min_le_right ..))),
    tableOp cap routines rl (by dsimp [rl];omega) (fun i => spanOp cap (i.castLE (Nat.min_le_right ..))),
    u32Op cap diff (by unfold work; omega) live position mainSize (by decide),
    u32Op cap add (by unfold work; omega) banks routines charge (by decide)]

theorem directoryOp_eq (cap : Nat) (st : DirectoryFile.State cap rows) :
    (directoryOp cap).effect st = parseRows st := by
  let bl := min (cap/2) 64
  let rl := min cap 255
  let pass := fun (x : Fin bl) => x.castLE (Nat.min_le_right (cap/2) 64)
  let fn := fun (x : Fin rl) => x.castLE (Nat.min_le_right cap 255)
  have banks_ (s : DirectoryFile.State cap rows) := counted_eq banks bl (by dsimp [bl]; omega)
    (fun i => bankOp cap (pass i)) (fun i => bankStep (pass i)) (fun _ => bankStep_eq _) s
  have lengths_ (s : DirectoryFile.State cap rows) := counted_eq routines rl (by dsimp [rl]; omega)
    (fun i => lengthOp cap (fn i)) (fun i => sizeStep (fn i)) (fun _ => lengthOp_eq _) s
  have spans_ (s : DirectoryFile.State cap rows) := counted_eq routines rl (by dsimp [rl]; omega)
    (fun i => spanOp cap (fn i)) (fun i => spanStep (fn i)) (fun _ _ => rfl) s
  unfold directoryOp
  simp only [DirectoryCode.list, List.foldr_cons,List.foldr_nil,DirectoryCode.seq,DirectoryCode.skip,
    clearOp,Option.bind_some,bindSome]
  unfold parseRows
  rw [banks_ (st.set arena 0)]
  apply congrArg ((counted banks bl (fun i => bankStep (pass i)) (st.set arena 0)).bind)
  funext b; apply congrArg ((checkCursors b).bind)
  funext t; rw [lengths_ t]; apply congrArg ((counted routines rl (fun i => sizeStep (fn i)) t).bind)
  funext u; rw [spans_ u]; apply congrArg ((counted routines rl (fun i => spanStep (fn i)) u).bind)
  funext v; exact finalWords v

def body (cap : Nat) : Body (size cap) := .seq (.literal (zeroPin cap) false) (directoryOp cap).body

/-- The complete scalar gate machine refines its word-and-byte semantics
even with arbitrary garbage in every private scratch pin and unused row. -/
theorem body_eq (cap : Nat) (f : Frame (size cap)) (fit : ((state cap f).word live).toNat ≤ cap) :
    Option.Rel (fun g expected => ready cap g ∧ state cap g = expected)
      (run (body cap) f) ((directoryOp cap).effect (state cap f)) := by
  let clean : Frame (size cap) := fun j => if j=zeroPin cap then false else f j
  have ref : state cap clean=state cap f := by
    apply DirectoryFile.view_same (file cap)
    · intro i
      have off : (bytes cap).localPin (zeroPin cap)=none := by
        simp [bytes,zeroPin,args,zero,Layout.slice,memory]; omega
      have neq : (bytes cap).pin i ≠ zeroPin cap := fun eq => by
        rw [←eq,(bytes cap).read_pin] at off; contradiction
      change clean ((bytes cap).pin i) = _
      rw [show clean ((bytes cap).pin i) = f ((bytes cap).pin i) from if_neg neq]; rfl
    · intro r i
      have off := offZero cap r
      have neq : (words cap r).pin i ≠ zeroPin cap := fun eq => by
        rw [←eq,(words cap r).read_pin] at off; contradiction
      exact if_neg neq
  have ok : ready cap clean := ⟨by simp [clean],by rw [ref]; exact fit⟩
  have proof := (directoryOp cap).correct clean ok
  rw [ref] at proof
  exact proof

end RegScript.NanoBase.DirectoryMachine
