import RegScript.Nano.Control.RecordPorts
import RegScript.Nano.Program.Frame
import RegScript.Nano.Admission.Attempt
import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.RecordTape
open ReleaseControl ProgramTokens ProgramFrame CandidateProbe

abbrev scratch (n : Nat) := RecordPorts.width n+1
abbrev width (n : Nat) := RecordPorts.inputs n + (scratch n+ProgramFrame.size n)
def raw (n : Nat) := Product.left (RecordPorts.inputs n) (scratch n+ProgramFrame.size n)
private def work (n : Nat) := Product.right (RecordPorts.inputs n) (scratch n+ProgramFrame.size n)
private def trial (n : Nat) := (work n).inside (Product.left (scratch n) (ProgramFrame.size n))
def table (n : Nat) := (work n).inside (Product.right (scratch n) (ProgramFrame.size n))
private def target (c : Coord n) := (table n).inside (entry c)
private def trialRaw (n : Nat) := ((trial n).inside (Product.left (RecordPorts.width n) 1)).inside (RecordPorts.src n)
private def trialRow (n : Nat) := ((trial n).inside (Product.left (RecordPorts.width n) 1)).inside (RecordPorts.result n)
private def castPin (i : Fin a) : Source a := .pin i

private def state (d : Directory) (mode : Option Nat) (bs : Bytes) (dirty : Frame (scratch bs.length)) (rd : Reader) :=
  Product.pack (RecordPorts.data d mode bs) (Product.pack dirty (inputFrame bs.length rd mode.isSome))

private def blank (n : Nat) : Frame (scratch n) :=
  Attempt.input (Product.pack (fun _ : Fin (RecordPorts.inputs n) => false)
    (fun _ : Fin (RecordPorts.row n) => false))

private def reset (n : Nat) : Body (width n) :=
  ((trial n).link (Product.constant (blank n))).seq
    ((raw n).load (trialRaw n) castPin (List.finRange _))

private theorem rawApart (n : Nat) (i : Fin (RecordPorts.inputs n)) :
    (trialRaw n).localPin ((raw n).pin i) = none := by
  simp [trialRaw,trial,work,raw,Layout.inside,Product.right,Product.left,Layout.slice,Nat.not_le_of_gt i.isLt]

private theorem reset_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (dirty : Frame (scratch bs.length)) (rd : Reader) :
    run (reset bs.length) (state d mode bs dirty rd) =
      some (state d mode bs (Attempt.input (RecordPorts.input d mode bs)) rd) := by
  rw [reset,run,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,
    Layout.load_all _ _ (rawApart _) castPin]
  simp only [state,trialRaw,trial,work,raw,Layout.inside_get,Layout.inside_put,
    Product.left_put,Product.right_put,Product.left_get,Product.right_get,castPin,Source.read,
    blank,Attempt.input,RecordPorts.input,RecordPorts.src]

private def emit (c : Coord n) : Body (width n) :=
  .branch ((trial n).pin (Attempt.failedPin _))
    ((target c).link (Product.constant (RecordPorts.encode n none)))
    ((trialRow n).load (target c) castPin (List.finRange _))

private theorem rowApart (c : Coord n) (i : Fin (RecordPorts.row n)) :
    (target c).localPin ((trialRow n).pin i)=none := by
  simp only [target,table,trialRow,trial,work,Layout.inside,Layout.read_pin,Option.bind_some]
  let p := (Product.left (RecordPorts.width n) 1).pin ((RecordPorts.result n).pin i)
  change (((Product.right (scratch n) (ProgramFrame.size n)).localPin ((Product.left (scratch n) (ProgramFrame.size n)).pin p)).bind _) = none
  simp [Product.right,Product.left,Layout.slice,Nat.not_le_of_gt p.isLt]

private theorem emit_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (rd : Reader) (c : Coord bs.length)
    (g : Frame (RecordPorts.width bs.length)) (flag : Bool) (tok : Token)
    (seen : (Attempt.observe (Attempt.input g flag)).map (RecordPorts.output bs.length) =
      (LocalRecord.geometry tok).map (fun s => RecordPorts.encode bs.length (some s))) :
    run (emit c) (state d mode bs (Attempt.input g flag) rd) =
      some (state d mode bs (Attempt.input g flag) (replace rd c tok)) := by
  have bit : state d mode bs (Attempt.input g flag) rd ((trial bs.length).pin (Attempt.failedPin _)) = flag := by
    simp [state,trial,work,Layout.inside,Attempt.input,Attempt.failedPin]
  rw [emit,run,bit]
  cases flag with
  | true =>
    have invalid : LocalRecord.geometry tok=none := by
      simpa [Attempt.observe,Attempt.input,Attempt.failedPin] using seen.symm
    simp only [if_true,Layout.link_eq,Product.constant_eq,Option.map_some,state,target,table,work,Layout.inside_put,
      Layout.inside_get,Product.right_get,← invalid,entry_write,Product.right_put]
  | false =>
    cases h : LocalRecord.geometry tok with
    | none => simp [Attempt.observe,Attempt.input,Attempt.failedPin,h] at seen
    | some s =>
      have row : RecordPorts.output bs.length g = RecordPorts.encode bs.length (LocalRecord.geometry tok) := by
        simpa [Attempt.observe,Attempt.input,Attempt.failedPin,h] using seen
      rw [if_neg (by decide),Layout.load_all _ _ (rowApart c) castPin]
      unfold RecordPorts.output at row
      simp only [castPin,Source.read,
        trialRow,trial,target,table,work,Layout.inside_get,Layout.inside_put,state,Attempt.input,
        Product.left_get,Product.right_get,Product.right_put,row,entry_write]

def one (c : Coord n) : Body (width n) :=
  (reset n).seq (((trial n).link (Attempt.body (RecordPorts.body n c.pc c.len))).seq (emit c))

private theorem one_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (dirty : Frame (scratch bs.length)) (rd : Reader)
    (c : Coord bs.length) (valid : BatchPolicy.Valid d) :
    ∃ clean, run (one c) (state d mode bs dirty rd) =
      some (state d mode bs clean (replace rd c (source d mode bs c.pc c.len c.loops))) := by
  rcases Attempt.body_result (RecordPorts.body bs.length c.pc c.len) (RecordPorts.input d mode bs) with ⟨g,b,ran,seen⟩
  refine ⟨Attempt.input g b,?_⟩
  rw [one,run,reset_eq,Option.bind_some,run,Layout.link_eq]
  have get (s : Frame (scratch bs.length)) : (trial bs.length).get (state d mode bs s rd)=s := by
    simp [trial,work,state]
  have put (s t : Frame (scratch bs.length)) : (trial bs.length).put (state d mode bs s rd) t=state d mode bs t rd := by
    simp [trial,work,state]
  rw [get,ran,Option.map_some,put,Option.bind_some]
  apply emit_eq
  rw [seen,RecordPorts.body_eq d mode bs c.pc c.len c.loops valid]

private def coordinates (n : Nat) : List (Coord n) :=
  (List.finRange (n+1)).flatMap fun p => (List.finRange (n+1)).flatMap fun l =>
    (List.finRange (RoutineDepth.repeatLimit+1)).map fun d => ⟨p,l,d⟩

private def stages : List (Coord n) → Body (width n)
  | [] => .skip
  | c::cs => (stages cs).seq (one c)

private def applyRows (src rd : Reader) : List (Coord n) → Reader
  | [] => rd
  | c::cs => replace (applyRows src rd cs) c (src c.pc c.len c.loops)

private theorem stages_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (dirty : Frame (scratch bs.length)) (rd : Reader)
    (cs : List (Coord bs.length)) (valid : BatchPolicy.Valid d) :
    ∃ clean, run (stages cs) (state d mode bs dirty rd) =
      some (state d mode bs clean (applyRows (source d mode bs) rd cs)) := by
  induction cs with
  | nil => exact ⟨dirty,rfl⟩
  | cons c cs ih =>
    rcases ih with ⟨t,ran⟩
    rcases one_eq d mode bs t (applyRows (source d mode bs) rd cs) c valid with ⟨out,last⟩
    exact ⟨out,by rw [stages,run,ran,Option.bind_some]; exact last⟩

private theorem applied (src rd : Reader) (c : Coord n) (cs : List (Coord n)) (member : c∈cs) :
    applyRows src rd cs c.pc c.len c.loops = src c.pc c.len c.loops := by
  induction cs with
  | nil => simp at member
  | cons hd tl ih =>
    by_cases same : c=hd
    · subst hd; simp [applyRows,replace]
    · have diff : ¬(c.pc.val=hd.pc.val ∧ c.len.val=hd.len.val ∧ c.loops.val=hd.loops.val) := by
        rintro ⟨hp,hl,hd⟩
        apply same
        cases c; cases ‹Coord n›; congr <;> apply Fin.ext <;> assumption
      simp [applyRows,replace,diff,ih ((List.mem_cons.mp member).resolve_left same)]

def body (n : Nat) := stages (coordinates n)
def empty (n : Nat) (mode : Bool) : Frame (width n) :=
  Product.pack (fun _ : Fin (RecordPorts.inputs n) => false)
    (Product.pack (blank n) (inputFrame n (fun _ _ _ => .invalid) mode))

def input (d : Directory) (mode : Option Nat) (bs : Bytes) := state d mode bs (blank bs.length) (fun _ _ _ => .invalid)

theorem empty_put (d : Directory) (mode : Option Nat) (bs : Bytes) :
    (raw bs.length).put (empty bs.length mode.isSome) (RecordPorts.data d mode bs)=input d mode bs := by
  simp [raw,empty,input,state]

theorem body_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (valid : BatchPolicy.Valid d) :
    ∃ clean, run (body bs.length) (input d mode bs) = some (state d mode bs clean (source d mode bs)) := by
  rcases stages_eq d mode bs (blank bs.length) (fun _ _ _ => .invalid) (coordinates bs.length) valid with ⟨clean,ran⟩
  refine ⟨clean,?_⟩
  rw [body,input,ran]
  unfold state
  apply congrArg Option.some
  apply congrArg (Product.pack _)
  apply congrArg (Product.pack _)
  apply input_ext
  intro c
  apply applied
  simp only [coordinates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  exact ⟨c.pc,c.len,c.loops,rfl⟩

def scanBody (n : Nat) := (body n).seq ((table n).link (ProgramFrame.body n))



/-- Bytes used to reconstruct typed instruction operands are read back
from the immutable program region in the completed physical frame. -/
def bytePin (n : Nat) (i : Fin n) (j : Fin 8) : Fin (width n) :=
  (raw n).pin (BatchRecord.byte n i.val j)

def bytes (n : Nat) (f : Frame (width n)) : Bytes :=
  List.ofFn fun i : Fin n => octet f (bytePin n i)

theorem bytes_eq (d : Directory) (mode : Option Nat) (bs : Bytes) (f : Frame (width bs.length))
    (keep : (raw bs.length).get f = RecordPorts.data d mode bs) : bytes bs.length f = bs := by
  apply List.ext_getElem
  · simp [bytes]
  · intro i hi hj
    simp only [bytes,List.getElem_ofFn]
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j bound
    rw [octet_at _ _ ⟨j,bound⟩]
    let pin := BatchRecord.byte bs.length i ⟨j,bound⟩
    change (raw bs.length).get f pin=_
    rw [keep]
    exact BatchRecord.data_bytes d mode bs i hj _

def observe (n : Nat) (d : Directory) (mode : Option Nat) : Option (Frame (width n)) → Parsed
  | none => .invalid
  | some f => ProgramFrame.result n (source d mode (bytes n f)) mode.isSome (some ((table n).get f))

def scan (d : Directory) (_valid : BatchPolicy.Valid d) (mode : Option Nat) (bs : Bytes) :=
  observe bs.length d mode (run (scanBody bs.length) (input d mode bs))

theorem scan_eq_frame (d : Directory) (valid : BatchPolicy.Valid d) (mode : Option Nat) (bs : Bytes) :
    scan d valid mode bs = ProgramFrame.scan d mode bs := by
  rcases body_eq d mode bs valid with ⟨clean,ran⟩
  simp only [scan,scanBody,run,ran,Option.bind_some,Layout.link_eq,ProgramFrame.scan,ProgramFrame.read]
  have src (f : Frame (ProgramFrame.size bs.length)) :
      bytes bs.length ((table bs.length).put (state d mode bs clean (source d mode bs)) f)=bs := by
    apply bytes_eq d mode
    simp [table,work,raw,state]
  have current : (table bs.length).get (state d mode bs clean (source d mode bs)) =
      inputFrame bs.length (source d mode bs) mode.isSome := by simp [table,work,state]
  rw [current]
  cases run (ProgramFrame.body bs.length) (inputFrame bs.length (source d mode bs) mode.isSome) with
  | none => rfl
  | some f => simp [observe,src]


private def packed (d : Directory) (_valid : BatchPolicy.Valid d) := ProgramTokens.scan d

@[csimp] theorem scan_packed : scan = packed := by
  funext d valid mode bs
  unfold packed
  rw [scan_eq_frame,ProgramFrame.scan_packed]

theorem scan_eq (d : Directory) (valid : BatchPolicy.Valid d) (mode : Option Nat) (bs : Bytes) :
    scan d valid mode bs = ReleaseControl.scan d mode bs Scanner.frame := by rw [scan_packed,packed,ProgramTokens.scan_eq]


/-- Fill a raw tape and follow a start/length pair supplied by an outer
directory machine. The two words may use any pins outside the tape. -/
def windowBody (n : Nat) (root : Layout (width n) m) (pc len : Fin 32 → Fin m) : Body m :=
  (root.link (body n)).seq (ProgramFrame.windowBody n (root.inside (table n)) pc len)

/-- Expose the installed records and retain every pin outside the tape
when a bounded window is accepted. Rejection has no outgoing frame. -/
theorem window_state (bs : Bytes) (d : Directory) (mode : Option Nat) (root : Layout (width bs.length) m)
    (start len : Fin 32 → Fin m) (f : Frame m) (pc w : Fin (2^32)) (inside : pc.val+w.val≤bs.length)
    (offset : ∀ i, f (start i)=pc.val.testBit i.val) (extent : ∀ i, f (len i)=w.val.testBit i.val)
    (apartPc : ∀ i, root.localPin (start i)=none) (apartLen : ∀ i, root.localPin (len i)=none)
    (loaded : root.get f=input d mode bs) (valid : BatchPolicy.Valid d) :
    Option.Rel (fun g early => (root.inside (table bs.length)).get g =
        checkedFrame bs.length (source d mode bs) mode.isSome early ∧ ∀ i, root.localPin i=none → g i=f i)
      (run (windowBody bs.length root start len) f)
      (accepted (ProgramTokens.range (source d mode bs) mode.isSome w pc w ⟨0,0⟩ [])) := by
  obtain ⟨clean,ran⟩ := body_eq d mode bs valid
  rw [windowBody,run,Layout.link_eq,loaded,ran,Option.map_some,Option.bind_some,
    ProgramFrame.window_state _ _ _ _ _ (source_fits d mode bs) mode.isSome _ _ _ inside
      (fun i => by simpa [Layout.put,apartPc] using offset i)
      (fun i => by simpa [Layout.put,apartLen] using extent i) (by simp [table,work,state])]
  cases accepted (ProgramTokens.range (source d mode bs) mode.isSome w pc w ⟨0,0⟩ []) with
  | none => exact .none
  | some early =>
    refine .some ⟨Layout.get_put ..,?_⟩
    intro i off
    simp [Layout.put,Layout.inside,off]

theorem window_source (bs : Bytes) (d : Directory) (mode : Option Nat) (root : Layout (width bs.length) m)
    (start len : Fin 32 → Fin m) (f : Frame m) (pc w : Fin (2^32))
    (offset : ∀ i, f (start i)=pc.val.testBit i.val) (extent : ∀ i, f (len i)=w.val.testBit i.val)
    (separatePc : ∀ i, root.localPin (start i)=none) (separateLen : ∀ i, root.localPin (len i)=none)
    (loaded : root.get f=input d mode bs) (valid : BatchPolicy.Valid d) :
    ProgramFrame.windowResult bs.length (root.inside (table bs.length)) (source d mode bs) mode.isSome pc w
      (run (windowBody bs.length root start len) f) =
      if pc.val+w.val≤bs.length then
        ReleaseControl.scanRange d mode w pc ⟨0,0⟩ ((bs.drop pc.val).take w.val) [] Scanner.frame
      else .invalid := by
  rcases body_eq d mode bs valid with ⟨clean,ran⟩
  rw [windowBody,run,Layout.link_eq,loaded,ran,Option.map_some,Option.bind_some]
  apply ProgramFrame.window_source
  · intro i; simpa [Layout.put,separatePc] using offset i
  · intro i; simpa [Layout.put,separateLen] using extent i
  · simp [table,work,state]

end RegScript.NanoBase.RecordTape
