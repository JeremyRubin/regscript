import RegScript.Nano.Program.Tokens
import RegScript.Nano.Circuit.Product
import RegScript.Nano.Control.RecordLayout
import RegScript.Nano.Control.RecordShape

namespace RegScript.NanoBase.ProgramFrame
open ReleaseControl ProgramTokens Compile

/-! Every physical record contains a tag and three bounded binary
extents. The control pass can follow these pins without interpreting
an ordinary operand, routine id, bank distance or BATCH argument. -/

private abbrev bits := RecordPorts.bits
private abbrev rowWidth := RecordPorts.row
private abbrev rows (n : Nat) := (n+1)*((n+1)*((RoutineDepth.repeatLimit+1)*rowWidth n))
abbrev size (n : Nat) := rows n + 2

private def field (t : Token) (r : Fin 4) : Nat :=
  match t with
  | .invalid => 0
  | .marker => if r=0 then 1 else 0
  | .atom w _ => if r=0 then 2 else if r=1 then w else 0
  | .loop _ l => if r=0 then 3 else if r=1 then l else 0
  | .branch _ h y no => if r=0 then 4 else if r=1 then h else if r=2 then y else no

private def values (n : Nat) (rd : Reader) : Frame (rows n) :=
  pack fun start => pack fun len => pack fun loops =>
    pack fun r i => (field (rd start.val len.val loops.val) r).testBit i.val

private def cursor (n value : Nat) : Fin (n+1) := ⟨min n value,by omega⟩

private def pin (n start len loops : Nat) (r : Fin 4) (i : Fin (bits n)) : Fin (size n) :=
  (Product.left _ 2).pin (wire (cursor n start)
    (wire (cursor n len) (wire (cursor RoutineDepth.repeatLimit loops) (wire r i))))

private def status (mode stop : Bool) : Frame 2 := fun i => if i=0 then mode else stop
private def state (n : Nat) (rd : Reader) (mode stop : Bool) := Product.pack (values n rd) (status mode stop)
def stopPin (n : Nat) := (Product.right (rows n) 2).pin 1

private theorem stored (x : Fin a → Frame b) (r : Fin a) (i : Fin b) : pack x (wire r i) = x r i :=
  congrFun (congrFun (view_pack x) r) i

private theorem pin_eq (n : Nat) (rd : Reader) (mode stop : Bool) (start len loops : Nat)
    (r : Fin 4) (i : Fin (bits n)) (pc : start≤n) (inLen : len≤n) (deep : loops≤RoutineDepth.repeatLimit) :
    state n rd mode stop (pin n start len loops r i) = (field (rd start len loops) r).testBit i.val := by
  simp only [state,pin,Product.pack_left,values,stored,cursor,Nat.min_eq_right pc,Nat.min_eq_right inLen,
    Nat.min_eq_right deep]

/-- A binary extent selects a static destination. Out-of-range high
prefixes reject immediately. -/
def choose (pinAt : Fin w → Fin m) (cap : Nat) (k : Nat → Body m) : (t base : Nat) → t≤w → Body m
  | 0, base, _ => if base≤cap then k base else .reject
  | t+1, base, bound =>
    if base>cap then .reject else
    .branch (pinAt ⟨t,by omega⟩) (choose pinAt cap k t (base+2^t) (by omega))
      (choose pinAt cap k t base (by omega))

theorem choose_eq (p : Fin w → Fin m) (cap : Nat) (k : Nat → Body m) (t base : Nat) (bound : t≤w)
    (f : Frame m) (v : Nat) (enc : ∀ i, f (p i)=v.testBit i.val) :
    run (choose p cap k t base bound) f =
      if base+v%2^t≤cap then run (k (base+v%2^t)) f else none := by
  induction t generalizing base with
  | zero => by_cases h : base≤cap <;> simp [choose,h,run,Nat.mod_one]
  | succ t ih =>
    by_cases out : base>cap
    · simp [choose,out,run,show ¬base+v%2^(t+1)≤cap by omega]
    · rw [choose,if_neg out,run,enc,Nat.mod_pow_succ (x := v)]
      rcases Nat.mod_two_eq_zero_or_one (v/2^t) with h|h <;>
        simp [Nat.testBit_eq_decide_div_mod_eq,h,ih,Nat.add_assoc,Nat.add_comm (v%2^t) (2^t)]

private def selectField (n start len loops : Nat) (r : Fin 4) (cap : Nat) (k : Nat → Body (size n)) :=
  choose (pin n start len loops r) cap k (bits n) 0 (Nat.le_refl _)

private theorem limit (n : Nat) : n<2^(bits n) ∧ 4<2^(bits n) := by
  have h := @Nat.lt_log2_self n
  unfold bits RecordPorts.bits
  rw [show n.log2+3=(n.log2+1)+2 by omega,Nat.pow_add]
  have two : 2≤2^(n.log2+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n.log2+1)
  omega

private theorem select_eq (rd : Reader) (n start len loops : Nat) (mode stop : Bool)
    (r : Fin 4) (cap : Nat) (k : Nat → Body (size n)) (pc : start≤n) (inLen : len≤n)
    (deep : loops≤RoutineDepth.repeatLimit) (fits : field (rd start len loops) r < 2^(bits n)) :
    run (selectField n start len loops r cap k) (state n rd mode stop) =
      if field (rd start len loops) r ≤ cap then run (k (field (rd start len loops) r)) (state n rd mode stop) else none := by
  rw [selectField,choose_eq _ _ _ _ _ _ _ _ (fun i => pin_eq _ _ _ _ _ _ _ _ i pc inLen deep)]
  simp [Nat.mod_eq_of_lt fits]

private def marked (n : Nat) : Body (size n) :=
  (Product.right (rows n) 2).link (.literal 1 true)
private def continueWith (n : Nat) (a b : Body (size n)) := a.seq (.branch (stopPin n) .skip b)

private theorem marked_eq (n : Nat) (rd : Reader) (mode : Bool) :
    run (marked n) (state n rd mode false) = some (state n rd mode true) := by
  have changed : (fun i : Fin 2 => if i=1 then true else status mode false i) = status mode true := by
    funext i
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> rfl
  simp only [marked,state,Product.run_right,run,Option.map_some,changed]

private inductive Outcome where | invalid | marker | code
private def observed : Parsed → Outcome
  | .invalid => .invalid | .success => .marker | .code _ => .code

private def advance : Outcome → Outcome → Outcome
  | .code, next => next | other, _ => other

private def effect (n : Nat) (rd : Reader) (mode : Bool) : Outcome → Option (Frame (size n))
  | .invalid => none | .marker => some (state n rd mode true) | .code => some (state n rd mode false)

private theorem continue_eq (rd : Reader) (n : Nat) (mode : Bool) (a b : Body (size n)) (x y : Outcome)
    (ha : run a (state n rd mode false) = effect n rd mode x)
    (hb : run b (state n rd mode false) = effect n rd mode y) :
    run (continueWith n a b) (state n rd mode false) = effect n rd mode (advance x y) := by
  have flag (stop : Bool) : state n rd mode stop (stopPin n) = stop := by simp [state,stopPin,status]
  rw [continueWith,run,ha]
  cases x <;> simp only [advance,effect,Option.bind_none,Option.bind_some,run,flag,if_true,Bool.false_eq_true,if_false,hb]

private abbrev Builder n := Nat → Nat → Depth → Body (size n)
private abbrev Prior := Nat → Nat → Depth → Outcome

private def evalOne (prev : Prior) (rd : Reader) (start len : Nat) (depth : Depth) : Outcome :=
  match rd start len depth.loops with
  | .invalid => .invalid
  | .marker => .marker
  | .atom w _ => prev (start+w) (len-w) depth
  | .loop _ w =>
    if depth.loops≥RoutineDepth.repeatLimit then .invalid else
    advance (prev (start+3) w {depth with loops:=depth.loops+1}) (prev (start+3+w) (len-3-w) depth)
  | .branch _ head y no =>
    if depth.branches≥RoutineDepth.conditionalLimit then .invalid else
    let inner := {depth with branches:=depth.branches+1}
    advance (prev (start+head) y inner) (advance (prev (start+head+y) no inner)
      (prev (start+head+y+no) (len-head-y-no) depth))

private inductive ScanNode where
  | reject | marker
  | span (pc len : Nat) (depth : Depth)
  | both (a b : ScanNode)
  | choose (field : Fin 4) (cap : Nat) (next : Nat → ScanNode)

private def node (start len : Nat) (depth : Depth) : ScanNode :=
  .choose 0 4 fun tag => match tag with
    | 1 => .marker
    | 2 => .choose 1 len fun w => .span (start+w) (len-w) depth
    | 3 => if depth.loops≥RoutineDepth.repeatLimit then .reject else
      .choose 1 (len-3) fun w => .both (.span (start+3) w {depth with loops:=depth.loops+1})
        (.span (start+3+w) (len-3-w) depth)
    | 4 => if depth.branches≥RoutineDepth.conditionalLimit then .reject else
      let inner := {depth with branches:=depth.branches+1}
      .choose 1 len fun head => .choose 2 (len-head) fun y => .choose 3 (len-head-y) fun no =>
        .both (.span (start+head) y inner) (.both (.span (start+head+y) no inner)
          (.span (start+head+y+no) (len-head-y-no) depth))
    | _ => .reject

private def ScanNode.render (n pc len loops : Nat) (child : Builder n) : ScanNode → Body (size n)
  | .reject => .reject
  | .marker => marked n
  | .span start length depth => child start length depth
  | .both a b => continueWith n (a.render n pc len loops child) (b.render n pc len loops child)
  | .choose r cap k => selectField n pc len loops r cap (fun v => (k v).render n pc len loops child)

private def buildOne (n : Nat) (prev : Builder n) (start len : Nat) (depth : Depth) :=
  (node start len depth).render n start len depth.loops prev

private def Safe (rd : Reader) := ∀ start len loops, (rd start len loops).fits len

private theorem buildOne_eq (rd : Reader) (safe : Safe rd) (n : Nat) (mode : Bool) (start len : Nat) (d : Depth)
    (within : start+len≤n) (deep : d.loops≤RoutineDepth.repeatLimit) (branches : d.branches≤RoutineDepth.conditionalLimit) (prev : Builder n) (val : Prior)
    (ih : ∀ pc l (dep : Depth), pc+l≤n → dep.loops≤RoutineDepth.repeatLimit → dep.branches≤RoutineDepth.conditionalLimit →
      run (prev pc l dep) (state n rd mode false) = effect n rd mode (val pc l dep)) :
    run (buildOne n prev start len d) (state n rd mode false) = effect n rd mode (evalOne val rd start len d) := by
  have ok := safe start len d.loops
  have ⟨hn,h4⟩ := limit n
  have select (r : Fin 4) (cap) (k) (fits : field (rd start len d.loops) r < 2^(bits n)) :=
    select_eq rd n start len d.loops mode false r cap k (by omega) (by omega) deep fits
  unfold buildOne node evalOne
  simp only [ScanNode.render]
  cases ht : rd start len d.loops with
  | invalid => simp [ht] at select; rw [select 0]; rfl; simp [field]; omega
  | marker =>
    simp only [ht] at select
    rw [select 0 _ _ (by simpa [field] using (show 1<2^(bits n) by omega))]
    simp only [ScanNode.render,field,if_true,show 1≤4 by decide,marked_eq]
    cases mode <;> rfl
  | atom w a =>
    rw [ht] at ok
    obtain ⟨_,wfit⟩ := ok
    simp only [ht] at select
    rw [select 0 _ _ (by simpa [field] using (show 2<2^(bits n) by omega))]
    simp only [ScanNode.render,field,if_true,show 2≤4 by decide]
    rw [select 1 _ _ (by simpa [field] using (show w<2^(bits n) by omega))]
    simpa [ScanNode.render,field,wfit] using ih (start+w) (len-w) d (by omega) deep branches
  | loop last w =>
    rw [ht] at ok
    change 3+w≤len at ok
    simp only [ht] at select
    rw [select 0 _ _ (by simpa [field] using (show 3<2^(bits n) by omega))]
    simp only [field,if_true,show 3≤4 by decide]
    by_cases limitD : d.loops≥RoutineDepth.repeatLimit
    · simp [ScanNode.render,limitD,run,effect]
    · simp only [limitD,if_false,ScanNode.render]
      rw [select 1 _ _ (by simpa [field] using (show w<2^(bits n) by omega))]
      simp only [field,show (1 : Fin 4)≠0 by decide,if_false,if_true,show w≤len-3 by omega]
      apply continue_eq
      · apply ih <;> first | omega | exact branches | (dsimp; omega)
      · apply ih _ _ _ (by omega) deep branches
  | branch cond header y no =>
    rw [ht] at ok
    change 0<header ∧ header+y+no≤len at ok
    simp only [ht] at select
    rw [select 0 _ _ (by simpa [field] using (show 4<2^(bits n) by omega))]
    simp only [field,if_true,show 4≤4 by decide]
    by_cases limitD : d.branches≥RoutineDepth.conditionalLimit
    · simp [ScanNode.render,limitD,run,effect]
    · simp only [limitD,if_false,ScanNode.render]
      rw [select 1 _ _ (by simpa [field] using (show header<2^(bits n) by omega))]
      simp only [field,show (1 : Fin 4)≠0 by decide,if_false,if_true,show header≤len by omega]
      rw [select 2 _ _ (by simpa [field] using (show y<2^(bits n) by omega))]
      simp only [field,show (2 : Fin 4)≠0 by decide,show (2 : Fin 4)≠1 by decide,if_false,if_true,
        show y≤len-header by omega]
      rw [select 3 _ _ (by simpa [field] using (show no<2^(bits n) by omega))]
      simp only [field,show (3 : Fin 4)≠0 by decide,show (3 : Fin 4)≠1 by decide,show (3 : Fin 4)≠2 by decide,
        if_false,show no≤len-header-y by omega,if_true]
      apply continue_eq
      · apply ih <;> first | omega | exact deep | (dsimp; omega)
      · apply continue_eq <;> apply ih <;> first | omega | exact deep | (dsimp; omega)

private def evaluate (rd : Reader) (mode : Bool) : Nat → Prior
  | 0 => fun _ len _ => if len=0 then .code else .invalid
  | fuel+1 => fun pc len d => if len=0 then .code else evalOne (evaluate rd mode fuel) rd pc len d

private theorem followed (p : Parsed) (cont : List Instr → Parsed) (y : Outcome)
    (h : ∀ xs, observed (cont xs)=y) :
    observed (match p with | .code xs => cont xs | other => other) = advance (observed p) y := by
  cases p <;> first | rfl | apply h

private theorem evaluated (rd : Reader) (mode : Bool) (fuel start len : Nat) (d : Depth) (rev : List Instr) :
    observed (ProgramTokens.range rd mode fuel start len d rev) = evaluate rd mode fuel start len d := by
  induction fuel generalizing start len d rev with
  | zero => cases len <;> rfl
  | succ k ih =>
    cases len with
    | zero => rfl
    | succ len =>
      simp only [ProgramTokens.range,evaluate,Nat.succ_ne_zero,if_false,evalOne]
      cases rd start (len+1) d.loops with
      | invalid => rfl
      | marker => cases mode <;> rfl
      | atom w a => apply ih
      | loop last size =>
        dsimp only
        by_cases out : d.loops≥RoutineDepth.repeatLimit
        · simp [out,observed]
        simp only [out,if_false]
        rw [← ih (start+3) size _ []]
        apply followed; intro xs; apply ih
      | branch cond head yes no =>
        dsimp only
        by_cases out : d.branches≥RoutineDepth.conditionalLimit
        · simp [out,observed]
        simp only [out,if_false]
        rw [← ih (start+head) yes _ []]
        apply followed; intro ys
        rw [← ih (start+head+yes) no _ []]
        apply followed; intro ns; apply ih

/-- Identical subintervals at the same remaining fuel share one body,
including when reached from different IF or REPEAT headers. -/
private def memo (n : Nat) (build : Builder n) : Builder n :=
  let table := Vector.ofFn fun s : Fin (n+1) => Vector.ofFn fun l : Fin (n+1) =>
    Vector.ofFn fun r : Fin (RoutineDepth.repeatLimit+1) =>
    Vector.ofFn fun b : Fin (RoutineDepth.conditionalLimit+1) =>
      if s.val+l.val≤n then build s.val l.val ⟨r.val,b.val⟩ else .reject
  fun s l d => table[cursor n s][cursor n l][cursor RoutineDepth.repeatLimit d.loops][cursor RoutineDepth.conditionalLimit d.branches]

private theorem memo_eq (n : Nat) (f : Builder n) (s l : Nat) (d : Depth) (fit : s+l≤n)
    (loops : d.loops≤RoutineDepth.repeatLimit) (branches : d.branches≤RoutineDepth.conditionalLimit) :
    memo n f s l d = f s l d := by
  simp [memo,cursor,Nat.min_eq_right (show s≤n by omega),Nat.min_eq_right (show l≤n by omega),
    Nat.min_eq_right loops,Nat.min_eq_right branches,fit]

private def compile (n : Nat) : Nat → Builder n
  | 0 => fun _ len _ => if len=0 then .skip else .reject
  | fuel+1 =>
    let prev := memo n (compile n fuel)
    fun start len depth => if len=0 then .skip else buildOne n prev start len depth

private theorem compile_eq (rd : Reader) (safe : Safe rd) (mode : Bool) (n fuel start len : Nat) (d : Depth)
    (within : start+len≤n) (loops : d.loops≤RoutineDepth.repeatLimit) (branches : d.branches≤RoutineDepth.conditionalLimit) :
    run (compile n fuel start len d) (state n rd mode false) = effect n rd mode (evaluate rd mode fuel start len d) := by
  induction fuel generalizing start len d with
  | zero => cases len <;> rfl
  | succ fuel ih =>
    by_cases empty : len=0
    · simp [compile,evaluate,empty,run,effect]
    simp only [compile,evaluate,empty,if_false]
    apply buildOne_eq rd safe n mode start len d within loops branches
    intro s l dep fit lD bD
    rw [memo_eq _ _ _ _ _ fit lD bD]
    exact ih _ _ _ fit lD bD

def body (n : Nat) := compile n n 0 n ⟨0,0⟩

theorem body_eq (n : Nat) (rd : Reader) (mode : Bool) (safe : Safe rd) :
    run (body n) (state n rd mode false) =
      effect n rd mode (observed (ProgramTokens.range rd mode n 0 n ⟨0,0⟩ [])) := by
  rw [body,compile_eq rd safe, evaluated] <;> simp

private def number (f : Frame m) (p : Fin w → Fin m) :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin w => f (p i)))).toNat

private theorem number_eq (f : Frame m) (p : Fin w → Fin m) (v : Nat)
    (enc : ∀ i, f (p i)=v.testBit i.val) (fit : v<2^w) : number f p = v := by
  have val : (BitVec.ofBoolListLE (List.ofFn (fun i : Fin w => f (p i)))).cast (by simp) = BitVec.ofNat w v := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,hi,dite_true,Option.getD_some,enc,BitVec.getLsbD_ofNat,decide_true,Bool.true_and]
  have hv := congrArg BitVec.toNat val
  simpa only [number,BitVec.toNat_cast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] using hv

/-- The output retains the numeric record selected by each reachable
instruction. Atom data and control bytes come from the opcode reader.
Only the four geometry fields decide how the resulting tree is nested. -/
private def restore (n : Nat) (rd : Reader) (f : Frame (size n)) : Reader := fun pc len loops =>
  let get (r : Fin 4) := number f (pin n pc len loops r)
  match get 0 with
  | 1 => .marker
  | 2 => match rd pc len loops with | .atom _ a => .atom (get 1) a | _ => .invalid
  | 3 => match rd pc len loops with | .loop last _ => .loop last (get 1) | _ => .invalid
  | 4 => match rd pc len loops with
    | .branch cond _ _ _ => .branch cond (get 1) (get 2) (get 3)
    | _ => .invalid
  | _ => .invalid

private theorem decodedField (rd : Reader) (safe : Safe rd) (n pc len loops : Nat) (mode stop : Bool)
    (room : pc+len≤n) (depth : loops≤RoutineDepth.repeatLimit) (r : Fin 4) :
    number (state n rd mode stop) (pin n pc len loops r) = field (rd pc len loops) r := by
  have ok := safe pc len loops
  have ⟨hn,h4⟩ := limit n
  apply number_eq _ _ _ (fun i => pin_eq _ _ _ _ _ _ _ _ i (by omega) (by omega) depth)
  cases ht : rd pc len loops with
  | invalid => simp [field]; omega
  | marker => simp [field]; split <;> omega
  | atom w a =>
    rw [ht] at ok; change 0<w ∧ w≤len at ok
    simp only [field]; split <;> first | omega | (split <;> omega)
  | loop last w =>
    rw [ht] at ok; change 3+w≤len at ok
    simp only [field]; split <;> first | omega | (split <;> omega)
  | branch cond head y no =>
    rw [ht] at ok; change 0<head ∧ head+y+no≤len at ok
    simp only [field]; split <;> first | omega | (split <;> first | omega | (split <;> omega))

private theorem restore_eq (rd : Reader) (safe : Safe rd) (n pc len loops : Nat) (mode stop : Bool)
    (room : pc+len≤n) (depth : loops≤RoutineDepth.repeatLimit) :
    restore n rd (state n rd mode stop) pc len loops = rd pc len loops := by
  have value := decodedField rd safe n pc len loops mode stop room depth
  simp only [restore,value]
  cases rd pc len loops <;> rfl

private theorem rebuilt (rd : Reader) (safe : Safe rd) (mode : Bool) (n fuel pc len : Nat) (d : Depth)
    (rev : List Instr) (room : pc+len≤n) (deep : d.loops≤RoutineDepth.repeatLimit) :
    ProgramTokens.range (restore n rd (state n rd mode false)) mode fuel pc len d rev =
      ProgramTokens.range rd mode fuel pc len d rev := by
  induction fuel generalizing pc len d rev with
  | zero => cases len <;> rfl
  | succ fuel ih =>
    cases len with
    | zero => rfl
    | succ len =>
      simp only [ProgramTokens.range,restore_eq rd safe n pc (len+1) d.loops mode false room deep]
      cases ht : rd pc (len+1) d.loops with
      | invalid | marker => rfl
      | atom w a =>
        have ok := safe pc (len+1) d.loops
        rw [ht] at ok; change 0<w ∧ w≤len+1 at ok
        exact ih _ _ _ _ (by omega) deep
      | loop last w =>
        have ok := safe pc (len+1) d.loops
        rw [ht] at ok; change 3+w≤len+1 at ok
        dsimp only
        by_cases limitD : d.loops≥RoutineDepth.repeatLimit
        · simp [limitD]
        simp only [limitD,if_false,
          ih (pc+3) w {d with loops:=d.loops+1} [] (by omega) (show d.loops+1≤RoutineDepth.repeatLimit by omega),
          ih (pc+3+w) (len+1-3-w) d _ (by omega) deep]
      | branch cond h y no =>
        have ok := safe pc (len+1) d.loops
        rw [ht] at ok; change 0<h ∧ h+y+no≤len+1 at ok
        dsimp only
        by_cases limitD : d.branches≥RoutineDepth.conditionalLimit
        · simp [limitD]
        simp only [limitD,if_false,
          ih (pc+h) y {d with branches:=d.branches+1} [] (by omega) deep,
          ih (pc+h+y) no {d with branches:=d.branches+1} [] (by omega) deep,
          ih (pc+h+y+no) (len+1-h-y-no) d _ (by omega) deep]

def inputFrame (n : Nat) (rd : Reader) (mode : Bool) := state n rd mode false

def result (n : Nat) (rd : Reader) (mode : Bool) : Option (Frame (size n)) → Parsed

  | none => .invalid
  | some f => if f (stopPin n) then .success else ProgramTokens.range (restore n rd f) mode n 0 n ⟨0,0⟩ []

def read (n : Nat) (rd : Reader) (mode : Bool) : Parsed :=
  result n rd mode (run (body n) (inputFrame n rd mode))

theorem read_eq (n : Nat) (rd : Reader) (mode : Bool) (safe : Safe rd) :
    read n rd mode = ProgramTokens.range rd mode n 0 n ⟨0,0⟩ [] := by
  rw [read,inputFrame,body_eq _ _ _ safe]
  unfold result
  have tree := rebuilt rd safe mode n n 0 n ⟨0,0⟩ [] (by omega) (Nat.zero_le _)
  cases h : ProgramTokens.range rd mode n 0 n ⟨0,0⟩ [] with
  | invalid | success => simp [observed,effect,state,stopPin,status]
  | code xs =>
    rw [h] at tree
    simp only [observed,effect]
    have keep : state n rd mode false (stopPin n) = false := by simp [state,stopPin,status]
    simp [keep,tree]

/-- Select a bounded interval from two live little-endian words on the
caller frame. Only record and status pins are writable. Out-of-range
starts and extents reject before they can address another interval. -/
def windowBody (n : Nat) (table : Layout (size n) m) (start len : Fin 32 → Fin m) : Body m :=
  choose start n (fun pc => choose len (n-pc) (fun w => table.link (compile n w pc w ⟨0,0⟩)) 32 0 (by decide))
    32 0 (by decide)

def windowResult (n : Nat) (table : Layout (size n) m) (rd : Reader) (mode : Bool) (pc len : Nat) :
    Option (Frame m) → Parsed
  | none => .invalid
  | some f => if table.get f (stopPin n) then .success else
    ProgramTokens.range (restore n rd (table.get f)) mode len pc len ⟨0,0⟩ []

def accepted : Parsed → Option Bool
  | .invalid => none | .success => some true | .code _ => some false

def checkedFrame (n : Nat) (rd : Reader) (mode early : Bool) := state n rd mode early

theorem checked_stop (n : Nat) (rd : Reader) (mode early : Bool) :
    checkedFrame n rd mode early (stopPin n)=early := by simp [checkedFrame,state,stopPin,status]

/-- A scan can change only the marker bit in the completed geometry
table. In particular the final main scan keeps every definition entry. -/
theorem window_state (n : Nat) (table : Layout (size n) m) (start len : Fin 32 → Fin m)
    (rd : Reader) (safe : ∀ pc w loops, (rd pc w loops).fits w) (mode : Bool) (f : Frame m)
    (pc w : Fin (2^32)) (inside : pc.val+w.val≤n) (offset : ∀ i, f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, f (len i)=w.val.testBit i.val) (loaded : table.get f=inputFrame n rd mode) :
    run (windowBody n table start len) f =
      (accepted (ProgramTokens.range rd mode w pc w ⟨0,0⟩ [])).map (fun early => table.put f (checkedFrame n rd mode early)) := by
  rw [windowBody,choose_eq _ _ _ _ _ _ _ _ offset,Nat.mod_eq_of_lt pc.isLt,Nat.zero_add,if_pos (by omega),
    choose_eq _ _ _ _ _ _ _ _ extent,Nat.mod_eq_of_lt w.isLt,Nat.zero_add,if_pos (by omega),Layout.link_eq,
    loaded,inputFrame,compile_eq rd safe mode n w pc w ⟨0,0⟩ inside (Nat.zero_le _) (Nat.zero_le _),
    ←evaluated rd mode w pc w ⟨0,0⟩ []]
  cases ProgramTokens.range rd mode w pc w ⟨0,0⟩ [] <;> rfl

theorem windowBody_eq (n : Nat) (table : Layout (size n) m) (start len : Fin 32 → Fin m)
    (rd : Reader) (safe : ∀ pc w loops, (rd pc w loops).fits w) (mode : Bool) (f : Frame m)
    (pc w : Fin (2^32)) (offset : ∀ i, f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, f (len i)=w.val.testBit i.val) (loaded : table.get f=inputFrame n rd mode) :
    windowResult n table rd mode pc w (run (windowBody n table start len) f) =
      if pc.val+w.val≤n then ProgramTokens.range rd mode w pc w ⟨0,0⟩ [] else .invalid := by
  rw [windowBody,choose_eq _ _ _ _ _ _ _ _ offset,Nat.mod_eq_of_lt pc.isLt,Nat.zero_add]
  by_cases inPc : pc.val≤n
  · rw [if_pos inPc,choose_eq _ _ _ _ _ _ _ _ extent,Nat.mod_eq_of_lt w.isLt,Nat.zero_add]
    by_cases room : pc.val+w.val≤n
    · rw [if_pos room,if_pos (by omega : w.val≤n-pc.val),Layout.link_eq,loaded,inputFrame,
        compile_eq rd safe mode n w pc w ⟨0,0⟩ room (Nat.zero_le _) (Nat.zero_le _),← evaluated rd mode w pc w ⟨0,0⟩ []]
      have tree := rebuilt rd safe mode n w pc w ⟨0,0⟩ [] room (Nat.zero_le _)
      cases h : ProgramTokens.range rd mode w pc w ⟨0,0⟩ [] with
      | invalid | success => simp [observed,effect,windowResult,state,stopPin,status]
      | code xs =>
        rw [h] at tree
        have active : state n rd mode false (stopPin n) = false := by simp [state,stopPin,status]
        simp [observed,effect,windowResult,active,tree]
    · rw [if_neg room,if_neg (by omega : ¬w.val≤n-pc.val)]; rfl
  · rw [if_neg inPc,if_neg (by omega : ¬pc.val+w.val≤n)]; rfl

/-- The decoded tree uses absolute offsets within the backing program. -/
theorem window_source (wire : Bytes) (d : Directory) (mode : Option Nat) (table : Layout (size wire.length) m)
    (start len : Fin 32 → Fin m) (f : Frame m) (pc w : Fin (2^32))
    (offset : ∀ i, f (start i)=pc.val.testBit i.val) (extent : ∀ i, f (len i)=w.val.testBit i.val)
    (loaded : table.get f=inputFrame wire.length (source d mode wire) mode.isSome) :
    windowResult wire.length table (source d mode wire) mode.isSome pc w (run (windowBody wire.length table start len) f) =
      if pc.val+w.val≤wire.length then
        ReleaseControl.scanRange d mode w pc ⟨0,0⟩ ((wire.drop pc.val).take w.val) [] Scanner.frame
      else .invalid := by
  rw [windowBody_eq _ _ _ _ _ (source_fits d mode wire) _ _ _ _ offset extent loaded]
  split
  · exact ProgramTokens.window_eq _ _ _ _ _ (by assumption)
  · rfl

def scan (d : Directory) (mode : Option Nat) (bs : Bytes) :=
  read bs.length (ProgramTokens.source d mode bs) mode.isSome

@[csimp] theorem scan_packed : scan = ProgramTokens.scan := by
  funext d mode bs
  exact read_eq _ _ _ (source_fits d mode bs)

theorem scan_eq (d : Directory) (mode : Option Nat) (bs : Bytes) :
    scan d mode bs = ReleaseControl.scan d mode bs Scanner.frame := by
  rw [scan_packed,ProgramTokens.scan_eq]

private def fixture : Directory := ⟨⟨0,1,none⟩,[],0,[[]],[],(0,[0]),[0],[0]⟩

#guard match scan fixture none [0x10,0x3f,0xf0,0x11,0,0,0x12,31,8,0,1,2,3,4,5,6,7,0x5c,0] with
  | .code [.atom 0 (.ordinary 0x10 [0x3f,0xf0]),.atom 3 (.ordinary 0x11 [0,0]),
      .atom 6 (.ordinary 0x12 [31,8,0,1,2,3,4,5,6,7]),.atom 17 (.call ⟨⟨0,[]⟩,[],none⟩)] => true
  | _ => false
#guard match scan fixture none [0x10,31,1,0xf0] with | .invalid => true | _ => false
#guard match scan fixture none [0x10,0xe0,0,1,2,3,4,5] with | .invalid => true | _ => false
#guard match scan fixture none [0x50,0,2,0x5c,0,0x60,1,9] with
  | .code [.loop 0 2 [.atom 3 (.call ⟨⟨0,[]⟩,[],none⟩)],.atom 5 (.ordinary 0x60 [1,9])] => true
  | _ => false
#guard match scan fixture none [0x53,0,1,1,0xf0,0xb0] with | .success => true | _ => false
#guard match scan fixture (some 0) [0x53,0,1,1,0xf0,0xb0] with | .success => true | _ => false
#guard match scan fixture none [0x53,0,2,2,0x5c,0,0x5c,0,0x5d,0,255,0x5c,0] with
  | .code [.branch 0 [.atom 4 (.call ⟨⟨0,[]⟩,[],none⟩)] [.atom 6 (.call ⟨⟨0,[]⟩,[],none⟩)],.atom 8 (.batch _),.atom 11 (.call ⟨⟨0,[]⟩,[],none⟩)] => true
  | _ => false
#guard match scan fixture none [0x5e,0] with
  | .code [.atom 0 (.call ⟨⟨0,[]⟩,[],some 0⟩)] => true
  | _ => false
#guard match scan fixture (some 0) [0x5e,0] with | .invalid => true | _ => false
#guard match scan fixture (some 0) [0x5c,0] with | .success => true | _ => false
#guard match scan fixture (some 1) [0x5c,0] with | .code [_] => true | _ => false
#guard match scan fixture (some 0) [0x5d,0] with | .success => true | _ => false
#guard match scan fixture none [0x5c,1] with | .invalid => true | _ => false
#guard (run (body 1) (inputFrame 1 (fun _ _ _ => .marker) false)).any (fun f => f (stopPin 1))
#guard (run (body 1) (inputFrame 1 (fun _ _ _ => .marker) true)).any (fun f => f (stopPin 1))


structure Coord (n : Nat) where
  pc : Fin (n+1)
  len : Fin (n+1)
  loops : Fin (RoutineDepth.repeatLimit+1)
  deriving DecidableEq

def entry (c : Coord n) : Layout (RecordPorts.row n) (size n) :=
  (((Product.left (rows n) 2).inside (Layout.row c.pc _)).inside (Layout.row c.len _)).inside (Layout.row c.loops _)

def replace (rd : Reader) (c : Coord n) (t : Token) : Reader := fun p l d =>
  if p=c.pc.val ∧ l=c.len.val ∧ d=c.loops.val then t else rd p l d

private theorem encode_field (n : Nat) (t : Token) : RecordPorts.encode n (LocalRecord.geometry t) =
    (pack fun r i => (field t r).testBit i.val : Frame (rowWidth n)) := by
  cases t <;> rfl

theorem entry_write (n : Nat) (rd : Reader) (mode : Bool) (c : Coord n) (t : Token) :
    (entry c).put (inputFrame n rd mode) (RecordPorts.encode n (LocalRecord.geometry t)) =
      inputFrame n (replace rd c t) mode := by
  simp only [entry,inputFrame,state,values,encode_field,Layout.inside_put,Layout.inside_get,Product.left_get,
    Layout.row_get,Layout.row_put,Product.left_put]
  congr 1
  apply congrArg pack
  funext p
  by_cases hp : p=c.pc
  · subst p
    simp only [if_true]
    apply congrArg pack
    funext l
    by_cases hl : l=c.len
    · subst l
      simp only [if_true]
      apply congrArg pack
      funext d
      by_cases hd : d=c.loops
      · subst d; simp [replace]
      · simp [replace,hd,Fin.val_ne_of_ne hd]
    · simp [replace,hl,Fin.val_ne_of_ne hl]
  · simp [replace,hp,Fin.val_ne_of_ne hp]

theorem input_ext (n : Nat) (rd rd' : Reader) (mode : Bool)
    (eqn : ∀ c : Coord n, rd c.pc c.len c.loops = rd' c.pc c.len c.loops) :
    inputFrame n rd mode = inputFrame n rd' mode := by
  unfold inputFrame state values
  congr 1
  apply congrArg pack
  funext p
  apply congrArg pack
  funext l
  apply congrArg pack
  funext d
  rw [eqn ⟨p,l,d⟩]


def fieldPins (n pc len loops : Nat) (table : Layout (size n) m) (r : Fin 4) : Fin (RecordPorts.bits n) → Fin m :=
  fun b => table.pin (pin n pc len loops r b)

theorem fieldPins_eq (n pc len loops : Nat) (rd : Reader) (mode : Bool) (table : Layout (size n) m)
    (f : Frame m) (room : pc+len≤n) (deep : loops≤RoutineDepth.repeatLimit)
    (safe : ∀ a b c, (rd a b c).fits b) (loaded : table.get f=inputFrame n rd mode) (r : Fin 4) :
    (BitVec.ofBoolListLE (List.ofFn (fun i => f (fieldPins n pc len loops table r i)))).toNat =
      RecordPorts.field (LocalRecord.geometry (rd pc len loops)) r := by
  have actual := decodedField rd safe n pc len loops mode false room deep r
  have encoded := congrArg (fun g => number g (pin n pc len loops r)) loaded
  change number (table.get f) (pin n pc len loops r) = _
  rw [encoded,inputFrame,actual]
  cases rd pc len loops <;> rfl

/-- Decode one physical geometry field into fixed control branches
elsewhere on the machine. The destinations may use the whole frame. -/
def useField (n pc len loops : Nat) (table : Layout (size n) m) (field : Fin 4) (cap : Nat)
    (next : Nat → Body m) : Body m :=
  choose (fieldPins n pc len loops table field) cap next (bits n) 0 (Nat.le_refl _)

theorem useField_eq (n pc len loops : Nat) (table : Layout (size n) m) (r : Fin 4) (cap : Nat)
    (next : Nat → Body m) (f : Frame m) (rd : Reader) (mode : Bool) (fitPc : pc≤n) (fitLen : len≤n)
    (deep : loops≤RoutineDepth.repeatLimit) (loaded : table.get f = inputFrame n rd mode) :
    run (useField n pc len loops table r cap next) f =
      let v := (RecordPorts.field (LocalRecord.geometry (rd pc len loops)) r) % 2^(RecordPorts.bits n)
      if v≤cap then run (next v) f else none := by
  have encoded (i : Fin (bits n)) :
      f (table.pin (pin n pc len loops r i)) = (field (rd pc len loops) r).testBit i.val := by
    change table.get f _=_
    rw [loaded]
    exact pin_eq _ _ _ _ _ _ _ _ _ fitPc fitLen deep
  have eqn : RecordPorts.field (LocalRecord.geometry (rd pc len loops)) r = field (rd pc len loops) r := by
    cases rd pc len loops <;> rfl
  unfold useField fieldPins
  rw [choose_eq _ _ _ _ _ _ _ _ encoded]
  simp only [Nat.zero_add,eqn]


private abbrev ReadFrame n := Frame (size n) → Option (Frame (size n))

private def ScanNode.read (n pc len loops : Nat) (child : Nat → Nat → Depth → ReadFrame n) :
    ScanNode → ReadFrame n
  | .reject, _ => none
  | .marker, f => run (marked n) f
  | .span start length depth, f => child start length depth f
  | .both a b, f => (a.read n pc len loops child f).bind fun g =>
      if g (stopPin n) then some g else b.read n pc len loops child g
  | .choose r cap k, f =>
      let v := number f (pin n pc len loops r)
      if v≤cap then (k v).read n pc len loops child f else none

private theorem ScanNode.read_eq (n pc len loops : Nat) (prev : Builder n) (child : Nat → Nat → Depth → ReadFrame n)
    (calls : ∀ start length depth f,run (prev start length depth) f=child start length depth f) (t : ScanNode) (f : Frame (size n)) :
    run (t.render n pc len loops prev) f=t.read n pc len loops child f := by
  induction t generalizing f with
  | reject | marker => rfl
  | span start length depth => exact calls ..
  | both a b ha hb =>
    change (run _ f).bind (fun g => if g (stopPin n) then some g else run _ g)=_
    simp only [ScanNode.read,ha,hb]
  | choose r cap k next =>
    let pins := pin n pc len loops r
    let val := BitVec.ofBoolListLE (List.ofFn fun i => f (pins i))
    have enc (i) : f (pins i)=val.toNat.testBit i.val := by
      change _=val.getLsbD i.val
      simp only [val,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
    have bound : val.toNat<2^(bits n) := by simpa [val] using val.isLt
    rw [ScanNode.render,selectField,choose_eq _ _ _ _ _ _ _ _ enc,Nat.mod_eq_of_lt bound,Nat.zero_add]
    change (if val.toNat≤cap then _ else _)=if val.toNat≤cap then _ else _
    split <;> first | apply next | rfl

private def readDepth (n : Nat) : Nat → Nat → Nat → Depth → ReadFrame n
  | 0, _, len, _, f => if len=0 then some f else none
  | fuel+1, pc, len, depth, f =>
    if len=0 then some f else
    (node pc len depth).read n pc len depth.loops (fun start length d g =>
      let s := min n start
      let l := min n length
      if s+l≤n then readDepth n fuel s l ⟨min RoutineDepth.repeatLimit d.loops,min RoutineDepth.conditionalLimit d.branches⟩ g
      else none) f

private theorem readDepth_eq (n fuel pc len : Nat) (d : Depth) (f : Frame (size n)) :
    run (compile n fuel pc len d) f=readDepth n fuel pc len d f := by
  induction fuel generalizing pc len d f with
  | zero => by_cases h : len=0 <;> simp [compile,readDepth,h,run]
  | succ fuel ih =>
    by_cases h : len=0
    · simp [compile,readDepth,h,run]
    simp only [compile,readDepth,h,if_false,buildOne]
    apply ScanNode.read_eq
    intro start length depth g
    by_cases fits : min n start+min n length≤n <;> simp [memo,cursor,fits,ih,run]

/-- Re-enter a validated routine at its caller's accumulated depths.
Both IF arms and all nested REPEAT bodies are checked before invocation.
A successful check preserves the complete caller frame. -/
def checkDepth (n pc len : Nat) (d : Depth) (table : Layout (size n) m) : Body m :=
  if pc+len≤n ∧ d.loops≤RoutineDepth.repeatLimit ∧ d.branches≤RoutineDepth.conditionalLimit then
    (table.link (compile n len pc len d)).seq (.branch (table.pin (stopPin n)) .reject .skip)
  else .reject

/-- Execute the same physical depth check by following the extent bits
on the live tape. Unreachable combinations of record fields and caller
depths never allocate their decision trees. -/
def checkDepthRun (n pc len : Nat) (depth : Depth) (table : Layout (size n) m) (f : Frame m) :=
  run (checkDepth n pc len depth table) f

private def evaluateDepth (n pc len : Nat) (d : Depth) (table : Layout (size n) m) (f : Frame m) :=
  if pc+len≤n ∧ d.loops≤RoutineDepth.repeatLimit ∧ d.branches≤RoutineDepth.conditionalLimit then do
    let sub ← readDepth n len pc len d (table.get f)
    if sub (stopPin n) then none else some (table.put f sub)
  else none

@[csimp] private theorem checkDepthRun_fast : @checkDepthRun=@evaluateDepth := by
  funext m n pc len d table f
  unfold checkDepthRun checkDepth evaluateDepth
  split
  · rw [run,Layout.link_eq,readDepth_eq]
    cases readDepth n len pc len d (table.get f) with
    | none => rfl
    | some g =>
      simp only [Option.map_some,Option.bind_some,bind,run]
      change (if table.get (table.put f g) (stopPin n) then none else some (table.put f g))=_
      rw [Layout.get_put]
  · rfl

theorem checkDepth_eq (n pc len : Nat) (d : Depth) (table : Layout (size n) m) (rd : Reader) (mode : Bool)
    (f : Frame m) (fit : ∀ p w l, (rd p w l).fits w) (loaded : table.get f=inputFrame n rd mode) :
    run (checkDepth n pc len d table) f =
      if pc+len≤n ∧ d.loops≤RoutineDepth.repeatLimit ∧ d.branches≤RoutineDepth.conditionalLimit then
        match ProgramTokens.range rd mode len pc len d [] with | .code _ => some f | _ => none
      else none := by
  by_cases h : pc+len≤n ∧ d.loops≤RoutineDepth.repeatLimit ∧ d.branches≤RoutineDepth.conditionalLimit
  · rw [checkDepth,if_pos h,if_pos h,run,Layout.link_eq,loaded,inputFrame,
      compile_eq rd fit mode n len pc len d h.1 h.2.1 h.2.2,← evaluated rd mode len pc len d []]
    have flag (stop : Bool) : table.put f (state n rd mode stop) (table.pin (stopPin n)) = stop := by
      change table.get (table.put f _) _ = _
      simp [state,stopPin,status]
    cases ProgramTokens.range rd mode len pc len d [] with
    | invalid => rfl
    | success => simp [observed,effect,run,flag]
    | code code =>
      have same : table.put f (state n rd mode false)=f := by
        change table.put f (inputFrame n rd mode)=f; rw [←loaded,table.put_get]
      have clear := flag false
      rw [same] at clear
      simp [observed,effect,run,same,clear]
  · simp [checkDepth,h,run]

end RegScript.NanoBase.ProgramFrame
