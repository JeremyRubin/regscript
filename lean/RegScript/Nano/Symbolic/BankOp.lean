import RegScript.Nano.Symbolic.Age

namespace RegScript.NanoBase.Symbolic
open Std.Tactic.BVDecide ReleaseControl

variable {env : BVExpr.Assignment} {ctx : VM.Context} {s : State} {t : ReleaseMachine.State}
local notation "Rel" => Represents env ctx

def fromRegister (os : List Nat) (dst : Nat) (s : State) (f : Value → State → Paths State) :
    Paths State :=
  match source os dst.toUInt8 s with
  | none => .reject
  | some v => do f v (← debit (VM.units v.length) s)

theorem fromRegister_eq (os : List Nat) (dst : Nat) (h : Rel s t)
    (f : Value → State → Paths State) (g : Bytes → ReleaseMachine.Op Unit)
    (step : ∀ v x y, Rel x y → Option.Rel Rel ((f v x).eval env)
      ((g (readValue env v) y).map Prod.snd)) :
    Option.Rel Rel ((fromRegister os dst s f).eval env)
      (((do
        let v ← ReleaseMachine.source os.head? dst.toUInt8
        ReleaseMachine.debit (VM.units v.length)
        g v : ReleaseMachine.Op Unit) t).map Prod.snd) := by
  simp only [fromRegister,bind,StateT.bind,source_eq os _ h]
  cases source os dst.toUInt8 s with
  | none => exact .none
  | some v =>
    have result := Paths.bind_rel (f := f v)
      (g := fun u => (g (readValue env v) u).map Prod.snd)
      (debit_eq (VM.units v.length) h) (step v)
    simp only [Option.bind_map,Function.comp_def] at result
    simp only [Option.map_some,Option.bind_some,Option.map_bind,
      show (readValue env v).length = v.length from List.length_map _]
    exact result

def copyBank (dst id age : Nat) (s : State) : Paths State := do
  let (v,x) ← readBank id age s
  write dst v x

theorem copyBank_eq (dst id age : Nat) (h : Rel s t) :
    Option.Rel Rel ((copyBank dst id age s).eval env)
      (((do ReleaseMachine.write dst (← ReleaseMachine.readBank id age) :
        ReleaseMachine.Op Unit) t).map Prod.snd) := by
  unfold copyBank
  simp only [bind,StateT.bind,Option.map_bind,Function.comp_def]
  apply Paths.bind_rel (readBank_eq id age h)
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨eq,rel⟩
  change readValue env a = b at eq
  subst b
  exact write_eq _ _ rel

def takeBank (dst id : Nat) (front : Bool) (s : State) : Paths State := do
  let (v,u) ← pop id front s
  write dst v (← debit (VM.units v.length) u)

theorem takeBank_eq (dst id : Nat) (front : Bool) (h : Rel s t) :
    Option.Rel Rel ((takeBank dst id front s).eval env)
      (((do
        let v ← ReleaseMachine.pop id front
        ReleaseMachine.debit (VM.units v.length)
        ReleaseMachine.write dst v : ReleaseMachine.Op Unit) t).map Prod.snd) := by
  unfold takeBank
  simp only [bind,StateT.bind,Option.map_bind,Function.comp_def]
  apply Paths.bind_rel (pop_eq id front h)
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨eq,rel⟩
  change readValue env a = b at eq
  subst b
  have result := Paths.bind_rel (f := write dst a)
    (g := fun y => (ReleaseMachine.write dst (readValue env a) y).map Prod.snd)
    (debit_eq (VM.units a.length) rel) (fun _ _ h => write_eq dst a h)
  simp only [Option.bind_map,Function.comp_def] at result
  rw [show (readValue env a).length = a.length from List.length_map _]
  exact result

private theorem copy_outside (id dst k : Nat) (b : Bank) (got : s.banks[id]? = some b)
    (outside : b.values.length ≤ k) :
    (copyBank dst id k s).eval env = none := by
  have miss : peek id k s = none := by
    simp [peek,got,List.getElem?_eq_none (show b.values.reverse.length ≤ k by simpa)]
  simp only [copyBank,readBank,miss]
  rfl

private theorem replace_outside (os : List Nat) (id dst k : Nat) (b : Bank)
    (got : s.banks[id]? = some b) (outside : b.values.length ≤ k) :
    (fromRegister os dst s (replace id k)).eval env = none := by
  unfold fromRegister
  split
  · rfl
  · rw [Paths.eval_bind]
    unfold debit
    split
    · simp only [Paths.eval,Option.bind_some,replace,got,if_neg
        (show ¬ (k < b.values.length ∧ _) from fun h => Nat.not_lt.mpr outside h.1)]
    · rfl

def bankOp (os : List Nat) (dst kind id : Nat) (age : Option BankAge) (s : State) :
    Paths State :=
  if dst < 15 then
    let front := kind == 0xa2 && (id &&& 64) != 0
    let id := if front then id &&& 0xbf else id
    match s.banks[id]? with
    | none => .reject
    | some b =>
      let n := b.values.length
      let op := if front then 7 else if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0
      match op with
      | 0 =>
        match age with
        | none => .reject
        | some a => withAge os a n s (copyBank dst id)
      | 1 | 2 => fromRegister os dst s (push id (op = 1))
      | 3 | 4 => takeBank dst id (op = 4) s
      | 5 => write dst ((ReleaseWords.word n.toUInt32.toNat).map ShaMessage.literal) s
      | 6 =>
        match age with
        | none => .reject
        | some a => withAge os a n s (fun k u => fromRegister os dst u (replace id k))
      | 7 => fromRegister os dst s (pushFront id)
      | _ => .reject
  else .reject

theorem bankOp_eq (os : List Nat) (dst kind id : Nat) (age : Option BankAge) (h : Rel s t) :
    Option.Rel Rel ((bankOp os dst kind id age s).eval env)
      ((ReleaseMachine.bankOp os.head? dst kind id age t).map Prod.snd) := by
  unfold bankOp ReleaseMachine.bankOp guard
  split
  · rw [pure_bind]
    let front := kind == 0xa2 && (id &&& 64) != 0
    let index := if front then id &&& 0xbf else id
    have count : ReleaseMachine.bankCount index t =
        s.banks[index]?.map (fun b => (b.values.length,t)) := by
      simp only [ReleaseMachine.bankCount,bind,StateT.bind,bank_eq _ h]
      cases s.banks[index]? <;> simp only [Option.map_none,Option.map_some,Option.bind_some,
        Bank.read,List.length_map] <;> rfl
    rw [show (if (kind == 0xa2 && (id &&& 64) != 0) then id &&& 0xbf else id) = index from rfl]
    simp only [bind,StateT.bind,count]
    cases got : s.banks[index]? with
    | none => exact .none
    | some b =>
      simp only [Option.map_some,Option.bind_some]
      generalize (if (kind == 0xa2 && (id &&& 64) != 0) then 7 else
        if kind < 0xa0 then (kind-0x40)/16 else kind-0xa0) = tag
      have lift (a : BankAge) : (liftM (some a) : ReleaseMachine.Op BankAge) t = some (a,t) := rfl
      match tag with
      | 0 =>
        cases age with
        | none => exact .none
        | some a =>
          have result := withAge_eq os a b.values.length h (copyBank dst index)
            (fun k hk => copy_outside index dst k b got hk)
            (fun k x => ((do ReleaseMachine.write dst (← ReleaseMachine.readBank index k) :
              ReleaseMachine.Op Unit) x).map Prod.snd)
            (R := Rel) (fun k _ _ rel => copyBank_eq dst index k rel)
          simp only [StateT.bind,bind,lift,Option.bind_some]
          rw [Option.map_bind]
          exact result
      | 1 | 2 =>
        exact fromRegister_eq os dst h (push index _) (ReleaseMachine.push index _)
          (fun v _ _ rel => push_eq _ _ v rel)
      | 3 | 4 => exact takeBank_eq dst index _ h
      | 5 =>
        have result := write_eq dst
          ((ReleaseWords.word b.values.length.toUInt32.toNat).map ShaMessage.literal) h
        rw [literal_eq] at result
        exact result
      | 6 =>
        cases age with
        | none => exact .none
        | some a =>
          let store (k : Nat) : ReleaseMachine.Op Unit := do
            let v ← ReleaseMachine.source os.head? dst.toUInt8
            ReleaseMachine.debit (VM.units v.length)
            ReleaseMachine.replace index k v
          have result := withAge_eq os a b.values.length h
            (fun k u => fromRegister os dst u (replace index k))
            (fun k hk => replace_outside os index dst k b got hk)
            (fun k x => (store k x).map Prod.snd) (R := Rel)
            (fun k _ _ rel => fromRegister_eq os dst rel (replace index k)
              (ReleaseMachine.replace index k) (fun v _ _ r => replace_eq _ _ v r))
          simp only [StateT.bind,bind,lift,Option.bind_some]
          rw [Option.map_bind]
          exact result
      | 7 =>
        exact fromRegister_eq os dst h (pushFront index) (ReleaseMachine.pushFront index)
          (fun v _ _ rel => pushFront_eq _ v rel)
      | _+8 => exact .none
  · exact .none

end RegScript.NanoBase.Symbolic
