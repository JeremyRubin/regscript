import RegScript.Execute

namespace RegScript.VM.CPolicyScalar
open PolicyNumber

@[export regscript_policy_small_len]
def smallLen (n : UInt16) : UInt8 := if n = 0 then 0 else if n < 128 then 1 else 2

@[export regscript_policy_small_byte]
def smallByte (n : UInt16) (i : UInt8) : UInt8 :=
  if i = 0 then n.toUInt8 else (n >>> 8).toUInt8

private def small (n : UInt16) : Bytes :=
  match smallLen n with
  | 0 => []
  | 1 => [smallByte n 0]
  | _ => [smallByte n 0, smallByte n 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Every legal cell length and stack depth fits this two-byte numeric result. -/
theorem encode_small : ∀ n : Fin 1001, encode (Int.ofNat n.val) = small (UInt16.ofNat n.val) := by
  decide +kernel

theorem depth_eq (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (st : Machine)
    (bound : st.stack.length ≤ 1000) :
    policy ctx frame offset dst [0x16] st =
      st.write dst (small (UInt16.ofNat st.stack.length)) := by
  simpa [policy] using congrArg (st.write dst) (encode_small ⟨_, by omega⟩)

theorem size_eq (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (sel : UInt8)
    (st : Machine) (v : Bytes) (value : st.source frame.ordinals.head? sel = some v)
    (bound : v.length ≤ 520) :
    policy ctx frame offset dst [0x0b, sel] st = st.write dst (small (UInt16.ofNat v.length)) := by
  simpa [policy, value] using congrArg (st.write dst) (encode_small ⟨_, by omega⟩)

theorem move_eq (ctx : Context) (frame : ExecFrame) (offset dst : Nat) (sel : UInt8) (st : Machine) :
    policy ctx frame offset dst [0x15, sel] st = (do
      let v ← st.source frame.ordinals.head? sel
      (← st.debit (units v.length)).write dst v) := by rfl

/-- Bitcoin truth only treats a nonzero high sign bit specially on the last byte. -/
@[export regscript_policy_truth_byte]
def truthByte (value : UInt8) (last : Bool) : Bool :=
  value != 0 && (!last || value != 128)

theorem truth_snoc (x : Bytes) (last : UInt8) : scriptTruthy (x ++ [last]) =
    ((!x.all (· == 0)) || truthByte last true) := by
  simp only [scriptTruthy, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    List.reverse_append, List.reverse_singleton, List.singleton_append, truthByte, Bool.not_true,
    Bool.false_or]
  by_cases hn : last = 128
  · subst last
    simp [List.all_reverse]
  · simp [hn]
    grind

theorem truth_witness (pre : Bytes) (last : UInt8) :
    scriptTruthy (pre ++ [last]) = true ↔
      (∃ b ∈ pre, truthByte b false = true) ∨ truthByte last true = true := by
  rw [truth_snoc]
  simp [truthByte, List.all_eq_false]

inductive TruthOp where | truth | not | both | either | verify

def TruthOp.code : TruthOp → UInt8
  | .truth => 3 | .not => 10 | .both => 8 | .either => 9 | .verify => 0x13

def TruthOp.binary : TruthOp → Bool
  | .both | .either => true
  | _ => false

@[export regscript_policy_truth_result]
def truthResult (kind : UInt8) (x y : Bool) : Bool :=
  match kind with
  | 10 => !x | 8 => x && y | 9 => x || y | _ => x

theorem truth_policy (op : TruthOp) (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (a b : UInt8) (st : Machine) :
    policy ctx frame offset dst (if op.binary then [op.code,a,b] else [op.code,a]) st =
      (do
        let x ← st.source frame.ordinals.head? a
        let y ← if op.binary then st.source frame.ordinals.head? b else some []
        let paid ← st.debit (units (x.length + y.length))
        let result := truthResult op.code (scriptTruthy x) (scriptTruthy y)
        if op.code == 0x13 then (if dst = 0 ∧ result then some paid else none)
        else paid.write dst (boolValue result)) := by
  cases op <;> simp [TruthOp.code, TruthOp.binary, truthResult, policy]
  cases st.source frame.ordinals.head? a <;> simp [guard]
  rename_i x
  by_cases hd : dst = 0 <;> simp [hd]
  cases st.debit (units x.length) <;> simp
  split <;> rfl

theorem equal_policy (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (a b : UInt8) (st : Machine) :
    policy ctx frame offset dst [2,a,b] st = (do
      let x ← st.source frame.ordinals.head? a
      let y ← st.source frame.ordinals.head? b
      (← st.debit (units (max x.length y.length))).write dst (boolValue (x == y))) := by rfl

end RegScript.VM.CPolicyScalar
