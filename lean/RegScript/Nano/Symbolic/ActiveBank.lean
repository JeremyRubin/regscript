import RegScript.Nano.Symbolic.ActiveFields

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage Extensions

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def region (k : Nat → Handler) : Handler :=
  nextByte fun r => ensure (r.toNat < 64) (k r.toNat)

theorem region_eq {k : Nat → Handler} {g : Nat → ReleaseMachine.Op Unit}
    (step : ∀ id, Correct env ctx (k id) (g id)) :
    Correct env ctx (region k) (Extensions.region >>= g) := by
  simp only [region, Extensions.region, bind_assoc, pure_bind]
  exact nextByte_eq fun r => ensure_eq _ fun _ => step r.toNat

def withBank (id : Nat) (k : Bank → Handler) : Handler := fun args s =>
  match s.banks[id]? with
  | none => .reject
  | some b => k b args s

theorem withBank_eq (id : Nat) {k : Bank → Handler} {g : ReleaseMachine.Bank → ReleaseMachine.Op Unit}
    (step : ∀ b, Correct env ctx (k b) (g (b.read env))) :
    Correct env ctx (withBank id k) (ReleaseMachine.bank id >>= g) := by
  intro args s t h
  have current : RepresentsCode env ctx args s {t with code := args} := {h with code := rfl}
  simp only [withBank, StateT.run, bind, StateT.bind, bank_eq id current]
  cases s.banks[id]? with
  | none => exact .none
  | some b => exact step b args s t h

def replaceBank (id : Nat) (b : Bank) (k : Handler) : Handler :=
  fun args s => k args (setBank id b s)

theorem replaceBank_eq (id : Nat) (b : Bank) {k : Handler} {g : ReleaseMachine.Op Unit}
    (step : Correct env ctx k g) : Correct env ctx (replaceBank id b k)
      (ReleaseMachine.setBank id (b.read env) >>= fun _ => g) := by
  intro args s t h
  exact step args _ _ (setBank_eq id b h)

def storeBank (id : Nat) (b : Bank) : Handler :=
  lastStep (fun s => .done (setBank id b s))

theorem storeBank_eq (id : Nat) (b : Bank) :
    Correct env ctx (storeBank id b) (ReleaseMachine.setBank id (b.read env)) :=
  lastStep_eq fun _ _ _ h => .some (setBank_eq id b h)

def trim (os : List Nat) : Handler :=
  nextByte fun r =>
    let id := (r &&& 0x3f).toNat
    ensure (r &&& 0x40 = 0) <|
    withBank id fun b =>
      if r &&& 0x80 != 0 then storeBank id {b with values := []}
      else readNumber os fun front => readNumber os fun back =>
        indexed front (b.values.length + 1) fun i =>
        indexed back (b.values.length - i + 1) fun j =>
          storeBank id {b with values := (b.values.drop i).take (b.values.length - i - j)}

theorem trim_eq (os : List Nat) :
    Correct env ctx (trim os) (Trim.trim os.head?) := by
  simp only [trim, Trim.trim]
  refine nextByte_eq fun r => ensure_eq _ fun _ => withBank_eq _ fun b => ?_
  let id := (r &&& 0x3f).toNat
  split
  · exact storeBank_eq id {b with values := []}
  refine readNumber_eq os fun front => readNumber_eq os fun back => ?_
  let trimmed (i j : Nat) : ReleaseMachine.Op Unit := do
    let xs ← liftM (Trim.trimmed (b.read env).values i j)
    ReleaseMachine.setBank id {(b.read env) with values := xs}
  refine indexed_eq front _ (g := fun i => trimmed i (value64 env back).toNat) ?_ ?_
  · intro i hi
    refine indexed_eq back _ (g := trimmed i) ?_ ?_
    · intro j hj
      simp only [trimmed, Trim.trimmed, Bank.read, List.length_map, guard, if_pos (show i ≤ b.values.length ∧ j ≤ b.values.length - i by omega),
        pure_bind, ← List.map_drop, ← List.map_take]
      exact storeBank_eq id {b with values := (b.values.drop i).take (b.values.length - i - j)}
    · intro j hj
      simp only [trimmed, Trim.trimmed, Bank.read, List.length_map, guard, if_neg (show ¬ (i ≤ b.values.length ∧ j ≤ b.values.length - i) by omega)]
      rfl
  · intro i hi
    simp only [trimmed, Trim.trimmed, Bank.read, List.length_map, guard, show ¬ i ≤ b.values.length by omega, false_and,
      ↓reduceIte]
    rfl

def fixed32 (b : Bank) : Bool := !b.shape.isVariable && b.shape.width == 32

def loadPath (tx : TxGet.Context) (id : Nat) (x : BVExpr 64) : Handler :=
  indexed x tx.tx.inputs.length fun i =>
  decoded (tx.path i) fun path =>
  withBank id fun b =>
  ensure (fixed32 b ∧ 128 ≤ b.shape.capacity) <|
  charge (VM.units (32 * path.siblings.length)) <|
    storeBank id {b with values := path.siblings.map (List.map literal)}

theorem loadPath_eq (tx : TxGet.Context) (id : Nat) (x : BVExpr 64) :
    Correct env ctx (loadPath tx id x)
      (TapPath.loadPath tx id (value64 env x).toNat) := by
  refine indexed_eq x _ (g := TapPath.loadPath tx id) ?_ ?_
  · intro i _
    unfold TapPath.loadPath
    refine decoded_eq _ fun path => withBank_eq id fun b => ensure_eq _ fun _ => charge_eq _ ?_
    have step := storeBank_eq (env := env) (ctx := ctx) id
      {b with values := path.siblings.map (List.map literal)}
    have pair : readValue env ∘ List.map literal = _root_.id := funext (literal_eq env)
    simpa only [Bank.read, List.map_map, pair, List.map_id] using step
  · intro i outside
    simp only [TapPath.loadPath, TxGet.Context.path, dif_neg (Nat.not_lt.mpr outside)]
    rfl

end RegScript.NanoBase.Symbolic.Frame
