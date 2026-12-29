import RegScript.Nano.Symbolic.Read

namespace RegScript.NanoBase.Symbolic.Frame
open ShaMessage Std.Tactic.BVDecide

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def appendSegment (os : List Nat) (parts : List Value) (sel : UInt8)
    (k : List Value → Handler) : Handler :=
  if 128 ≤ sel.toNat ∧ sel.toNat < 192 then
    let n := sel.toNat - 127
    fun args s => match s.banks[0]? with
    | none => .reject
    | some b =>
      if n ≤ b.values.length ∧ parts.length + n ≤ 64 then
        let offset := b.values.length - n
        k (parts ++ b.values.drop offset) args
          (setBank 0 {b with values := b.values.take offset} s)
      else .reject
  else ensure (parts.length < 64) (selected os sel fun v => k (parts ++ [v]))

theorem appendSegment_eq (os : List Nat) (parts : List Value) (sel : UInt8)
    {k : List Value → Handler} {g : List Bytes → ReleaseMachine.Op Unit}
    (step : ∀ vs, Correct env ctx (k vs) (g (vs.map (readValue env)))) :
    Correct env ctx (appendSegment os parts sel k)
      (ReleaseMachine.appendSegment os.head? (parts.map (readValue env)) sel >>= g) := by
  simp only [appendSegment, ReleaseMachine.appendSegment, List.length_map]
  split
  · intro args s t h
    have current : RepresentsCode env ctx args s {t with code := args} := {h with code := rfl}
    simp only [StateT.run, bind, StateT.bind, bank_eq 0 current]
    cases s.banks[0]? with
    | none => exact .none
    | some b =>
      simp only [Option.map_some, Option.bind_some, Bank.read, List.length_map, guard]
      split
      · let offset := b.values.length - (sel.toNat-127)
        have result := step (parts ++ b.values.drop offset) args _ _
          (setBank_eq 0 {b with values := b.values.take offset} h)
        simp only [List.map_append, List.map_drop, Bank.read, List.map_take] at result
        exact result
      · exact .none
  · simp only [bind_assoc, pure_bind]
    refine ensure_eq _ fun _ => selected_eq os sel fun v => ?_
    simpa only [List.map_append, List.map_cons, List.map_nil] using step (parts ++ [v])

def gather (os : List Nat) (k : List Value → Handler) : Nat → List Value → Handler
  | 0, parts => k parts
  | n+1, parts => nextByte fun sel => appendSegment os parts sel (gather os k n)

theorem gather_eq (os : List Nat) (indexes : List Nat) (parts : List Value)
    {k : List Value → Handler} {g : List Bytes → ReleaseMachine.Op Unit}
    (step : ∀ vs, Correct env ctx (k vs) (g (vs.map (readValue env)))) :
    Correct env ctx (gather os k indexes.length parts)
      ((indexes.foldlM (init := parts.map (readValue env)) fun acc _ => do
        let sel ← ReleaseMachine.codeByte
        ReleaseMachine.appendSegment os.head? acc sel) >>= g) := by
  induction indexes generalizing parts with
  | nil => simpa only [List.foldlM_nil, pure_bind, List.length_nil, gather] using step parts
  | cons i rest ih =>
    simp only [List.foldlM_cons, bind_assoc, List.length_cons, gather]
    exact nextByte_eq fun sel => appendSegment_eq os parts sel ih

def segmentList (os : List Nat) (count : Nat) (k : List Value → Handler) : Handler :=
  ensure (count ≤ 64) <|
  charge (VM.units count) <|
  gather os (fun parts => charge (VM.units parts.length) (k parts)) count []

theorem segmentList_eq (os : List Nat) (count : Nat)
    {k : List Value → Handler} {g : List Bytes → ReleaseMachine.Op Unit}
    (step : ∀ vs, Correct env ctx (k vs) (g (vs.map (readValue env)))) :
    Correct env ctx (segmentList os count k) (ReleaseMachine.segmentList os.head? count >>= g) := by
  simp only [segmentList, ReleaseMachine.segmentList, bind_assoc, pure_bind]
  refine ensure_eq _ fun _ => charge_eq _ ?_
  simpa only [List.length_range, List.map_nil] using
    (gather_eq (env := env) (ctx := ctx) os (List.range count) []
      (k := fun parts => charge (VM.units parts.length) (k parts))
      (g := fun parts => ReleaseMachine.debit (VM.units parts.length) >>= fun _ => g parts)
      (fun vs => by rw [List.length_map]; exact charge_eq _ (step vs)))

def segments (os : List Nat) (k : List Value → Handler) : Handler :=
  nextByte fun count => segmentList os count.toNat k

theorem segments_eq (os : List Nat)
    {k : List Value → Handler} {g : List Bytes → ReleaseMachine.Op Unit}
    (step : ∀ vs, Correct env ctx (k vs) (g (vs.map (readValue env)))) :
    Correct env ctx (segments os k) (ReleaseMachine.segments os.head? >>= g) := by
  simp only [segments, ReleaseMachine.segments, bind_assoc]
  exact nextByte_eq fun count => segmentList_eq os count.toNat step

def concat (os : List Nat) (dst : Nat) : Handler :=
  segments os fun parts =>
    let v := parts.flatten
    ensure (v.length ≤ 520) (charge (VM.units v.length) (lastStep (write dst v)))

theorem concat_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (concat os dst) (do
      let parts ← ReleaseMachine.segments os.head?
      guard (parts.flatten.length ≤ 520)
      ReleaseMachine.debit (VM.units parts.flatten.length)
      ReleaseMachine.write dst parts.flatten) := by
  unfold concat
  apply segments_eq
  intro parts
  have flat : (parts.map (readValue env)).flatten = readValue env parts.flatten := by
    simp only [readValue, List.map_flatten]
    rfl
  rw [flat]
  simp only [readValue, List.length_map]
  exact ensure_eq _ fun _ => charge_eq _ (writeLast_eq dst parts.flatten)

end RegScript.NanoBase.Symbolic.Frame
