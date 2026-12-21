import RegScript.Nano.Circuit.SparseFrame
import RegScript.Nano.Storage.PinRegion
import RegScript.Nano.Program.Frame
import RegScript.Nano.Admission.CandidateProbe
import RegScript.Nano.Encoding.CompactSelect

namespace RegScript.NanoBase.ControlBranch
open CandidateProbe

/-- A lowered action and an evaluator on the same physical pins.
Delay expansion until a caller requests the gate tree. -/
structure Checked (m : Nat) where
  body : Unit → Body m
  evaluate : Frame m → Option (Frame m)
  correct : ∀ f, run (body ()) f=evaluate f
  regions : Option (List (PinRegion m)) := none
  outside : ∀ rs, regions=some rs → ∀ f g, evaluate f=some g →
    ∀ i, (∀ r∈rs, ¬r.contains i) → g i=f i := by simp_all

def Checked.withRegions (a : Checked m) (regions : List (PinRegion m))
    (outside : ∀ f g, a.evaluate f=some g → ∀ i, (∀ r∈regions, ¬r.contains i) → g i=f i) : Checked m :=
  { a with regions := some regions, outside := by intro rs h;cases h;exact outside }

private def Checked.update (a : Checked m) (s : PinStore m) : Option (PinStore m) :=
  (a.evaluate s.read).map fun g => match a.regions with
    | none => PinStore.ofFrame g
    | some rs => PinRegion.update g rs s

private theorem Checked.update_eq (a : Checked m) (s : PinStore m) :
    (a.update s).map PinStore.read=a.evaluate s.read := by
  unfold update
  cases ran : a.evaluate s.read with
  | none => rfl
  | some g =>
    simp only [Option.map_some,Option.some.injEq]
    cases reg : a.regions with
    | none => rfl
    | some rs => exact PinRegion.update_eq _ _ _ (a.outside rs reg _ _ ran)

/-- A bounded word jump omits destinations above its public capacity.
Bits remain in the live machine frame between physical opcode arms. -/
inductive Plan (m : Nat) where
  | action (body : Body m)
  | checked (action : Checked m)
  | seq (a b : Plan m)
  | branch (pin : Fin m) (yes no : Plan m)
  | uleb (pins : UlebSelect.BytePins m) (available cap : Nat) (next : Nat → Nat → Plan m)
  | compact (pins : UlebSelect.BytePins m) (available cap : Nat)
      (hit : Nat → Nat → Plan m) (large : Nat → Plan m)
  | counted (last : Fin 8 → Fin m) (step : Plan m)
  | word {w : Nat} (pins : Fin w → Fin m) (cap : Nat) (next : Nat → Plan m)

def lower : Plan m → Body m
  | .action b => b
  | .checked a => a.body ()
  | .seq a b => (lower a).seq (lower b)
  | .branch i a b => .branch i (lower a) (lower b)
  | .uleb pins available cap k => UlebSelect.compile pins (min available 5) (min cap (2^32-1)) true
      (fun x w => lower (k x w)) 5
  | .compact p avail cap hit large => CompactSelect.body p (min avail 9) cap
      (fun v used => lower (hit v used)) (fun used => lower (large used))
  | .counted p step =>
    let one := lower step
    select (byteBits p) 0 (fun last => .repeatN (last+1) one)
  | .word p cap k => ProgramFrame.choose p cap (fun v => lower (k v)) _ 0 (Nat.le_refl _)

private def inputBytes (p : UlebSelect.BytePins m) (n : Nat) (f : Frame m) := List.ofFn (fun i : Fin n => octet f (p i.val))

private theorem bytes_ok (p : UlebSelect.BytePins m) (n : Nat) (f : Frame m) :
    UlebSelect.Encoded p f (inputBytes p n f) := by
  intro j hj i
  simp only [inputBytes,List.getElem_ofFn]
  exact (octet_at _ _ i).symm

private def compactPrefix (p : UlebSelect.BytePins m) (available : Nat) (f : Frame m) : Option (Nat × Nat) :=
  let data := inputBytes p (min available 9) f
  (VM.readCompact data).map (fun v => (v.1,data.length-v.2.length))

def eval : Plan m → Frame m → Option (Frame m)
  | .action b, f => run b f
  | .checked a, f => a.evaluate f
  | .seq a b, f => (eval a f).bind (eval b)
  | .branch i a b, f => if f i then eval a f else eval b f
  | .uleb p avail cap k, f => (UlebSelect.bounded (inputBytes p (min avail 5) f) cap).bind (fun v => eval (k v.1 v.2) f)
  | .compact p avail cap hit large, f =>
    (compactPrefix p avail f).bind (fun v => if cap<v.1 then eval (large v.2) f else eval (hit v.1 v.2) f)
  | .counted p step, f => ((octet f p).toNat+1).foldM (fun _ _ s => eval step s) f
  | .word p cap k, f =>
    let v := (bits (fun i => f (p i))).toNat
    if v≤cap then eval (k v) f else none

theorem correct (p : Plan m) (f : Frame m) : run (lower p) f = eval p f := by
  induction p generalizing f with
  | action a => rfl
  | checked a => exact a.correct f
  | seq a b ha hb => simp only [lower,run,ha,eval]; congr 1; funext; apply hb
  | branch i a b ha hb => cases h : f i <;> simp [lower,eval,run,h,ha,hb]
  | uleb p avail cap k ih =>
    let bs := inputBytes p (min avail 5) f
    have size : bs.length=min avail 5 := List.length_ofFn
    rw [lower,←size,UlebSelect.bounded_eq _ _ _ _ _ (bytes_ok p _ f),eval]
    cases UlebSelect.bounded bs cap with
    | none => rfl
    | some v => exact ih v.1 v.2 f
  | compact p avail cap hit large small big =>
    let bs := inputBytes p (min avail 9) f
    have size : bs.length=min avail 9 := List.length_ofFn
    rw [lower,←size,CompactSelect.body_eq _ _ _ _ _ _ (bytes_ok p _ f),eval]
    change _ = (((VM.readCompact bs).map (fun v => (v.1,bs.length-v.2.length))).bind _)
    cases VM.readCompact bs with
    | none => rfl
    | some v =>
      simp only [Option.bind_some,Option.map_some]
      split <;> first | apply big | apply small
  | counted p step ih =>
    rw [lower,select_byte p f (octet f p) (fun i => (octet_at _ _ i).symm),run,eval]
    congr 1
    funext _ _ st; exact ih st
  | word pins cap next ih =>
    let v := bits (fun i => f (pins i))
    have enc (i) : f (pins i)=v.toNat.testBit i.val := (bits_at (fun j => f (pins j)) i).symm
    rw [lower,ProgramFrame.choose_eq _ _ _ _ _ _ _ _ enc,Nat.mod_eq_of_lt v.isLt,Nat.zero_add]
    simp only [eval]
    split <;> first | apply ih | rfl

/-- Keep intermediate gate outputs in an array while following the live
control path. This also shares the instruction body between iterations. -/
def evalVector : Plan m → Vector Bool m → Option (Vector Bool m)
  | .action b, f => runVector b f
  | .checked a, f => (a.evaluate (readVector f)).map Vector.ofFn
  | .seq a b, f => (evalVector a f).bind (evalVector b)
  | .branch i a b, f => if f[i] then evalVector a f else evalVector b f
  | .uleb p avail cap k, f =>
    (UlebSelect.bounded (inputBytes p (min avail 5) (readVector f)) cap).bind (fun v => evalVector (k v.1 v.2) f)
  | .compact p avail cap hit large, f =>
    (compactPrefix p avail (readVector f)).bind (fun v => if cap<v.1 then evalVector (large v.2) f else evalVector (hit v.1 v.2) f)
  | .counted p step, f => ((octet (readVector f) p).toNat+1).foldM (fun _ _ s => evalVector step s) f
  | .word p cap k, f =>
    let v := (bits (fun i => readVector f (p i))).toNat
    if v≤cap then evalVector (k v) f else none

theorem evalVector_eq (p : Plan m) (f : Vector Bool m) :
    (evalVector p f).map readVector = eval p (readVector f) := by
  induction p generalizing f with
  | action b => exact runVector_eq b f
  | checked a =>
    simp only [eval,evalVector]
    cases a.evaluate (readVector f) with
    | none => rfl
    | some g => exact congrArg some (funext fun i => by simp [readVector])
  | seq a b ha hb =>
    rw [eval,evalVector,←ha]
    cases evalVector a f with
    | none => rfl
    | some g => exact hb g
  | branch p yes no hy hn => cases h : f[p] <;> simp [eval,evalVector,readVector,h,hy,hn]
  | uleb p avail cap k ih =>
    unfold evalVector eval
    cases UlebSelect.bounded (inputBytes p (min avail 5) (readVector f)) cap with
    | none => rfl
    | some v => exact ih _ _ f
  | compact p avail cap hit large small big =>
    unfold evalVector eval
    cases compactPrefix p avail (readVector f) with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      split <;> first | apply big | apply small
  | counted p step ih => exact foldM_map readVector _ _ ih _ f
  | word p cap k ih =>
    unfold evalVector eval
    by_cases ok : (bits (fun i => readVector f (p i))).toNat≤cap
    · rw [if_pos ok,if_pos ok,ih]
    · rw [if_neg ok,if_neg ok,Option.map_none]

def evalStore : Plan m → PinStore m → Option (PinStore m)
  | .action b, f => SparseFrame.storeRun b f
  | .checked a, f => a.update f
  | .seq a b, f => (evalStore a f).bind (evalStore b)
  | .branch i a b, f => if f.read i then evalStore a f else evalStore b f
  | .uleb p avail cap k, f =>
    (UlebSelect.bounded (inputBytes p (min avail 5) (PinStore.read f)) cap).bind (fun v => evalStore (k v.1 v.2) f)
  | .compact p avail cap hit large, f =>
    (compactPrefix p avail (PinStore.read f)).bind (fun v => if cap<v.1 then evalStore (large v.2) f else evalStore (hit v.1 v.2) f)
  | .counted p step, f => ((octet (PinStore.read f) p).toNat+1).foldM (fun _ _ s => evalStore step s) f
  | .word p cap k, f =>
    let v := (bits (fun i => PinStore.read f (p i))).toNat
    if v≤cap then evalStore (k v) f else none

theorem evalStore_eq (p : Plan m) (f : PinStore m) :
    (evalStore p f).map PinStore.read = eval p (PinStore.read f) := by
  induction p generalizing f with
  | action b => exact SparseFrame.storeRun_eq b f
  | checked a => exact a.update_eq f
  | seq a b ha hb =>
    rw [eval,evalStore,←ha]
    cases evalStore a f with
    | none => rfl
    | some g => exact hb g
  | branch p yes no hy hn => cases h : f.read p <;> simp [eval,evalStore,h,hy,hn]
  | uleb p avail cap k ih =>
    unfold evalStore eval
    cases UlebSelect.bounded (inputBytes p (min avail 5) (PinStore.read f)) cap with
    | none => rfl
    | some v => exact ih _ _ f
  | compact p avail cap hit large small big =>
    unfold evalStore eval
    cases compactPrefix p avail (PinStore.read f) with
    | none => rfl
    | some v =>
      simp only [Option.bind_some]
      split <;> first | apply big | apply small
  | counted p step ih => exact foldM_map PinStore.read _ _ ih _ f
  | word p cap k ih =>
    unfold evalStore eval
    by_cases ok : (bits (fun i => PinStore.read f (p i))).toNat≤cap
    · rw [if_pos ok,if_pos ok,ih]
    · rw [if_neg ok,if_neg ok,Option.map_none]

private def evaluateStore (p : Plan m) (f : Frame m) : Option (Frame m) :=
  (evalStore p (PinStore.ofFrame f)).map PinStore.read

@[csimp] private theorem eval_store : @eval=@evaluateStore := by
  funext m p f
  exact (evalStore_eq p (PinStore.ofFrame f)).symm

end RegScript.NanoBase.ControlBranch
