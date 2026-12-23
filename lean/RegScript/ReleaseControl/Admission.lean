import RegScript.ReleasePartitions

namespace RegScript.ReleaseControl

theorem bank_shape {dst kind : Nat} {args : Bytes} {atom : Atom} {rest : Bytes}
    (ok : ReleaseControl.bankFrame dst kind args = some (.special atom rest)) :
    ∃ id age, atom = .bank dst kind id age := by
  have shape (id : Nat) (bs : Bytes)
      (parsed : bankBody dst kind id bs ReleaseBatch.u32 = some (.special atom rest)) :
      ∃ id age, atom = .bank dst kind id age := by
    simp only [bankBody] at parsed
    split at parsed
    · split at parsed
      · split at parsed
        · split at parsed <;> cases parsed
          exact ⟨_,_,rfl⟩
        · split at parsed
          · simp only [bind,Option.bind_eq_some_iff] at parsed
            obtain ⟨⟨_,_⟩,_,result⟩ := parsed
            cases result
            exact ⟨_,_,rfl⟩
          · cases parsed
            exact ⟨_,_,rfl⟩
      · contradiction
    · cases parsed
      exact ⟨_,_,rfl⟩
  by_cases dstOk : dst < 15
  · by_cases ext : kind ≥ 160
    · cases args with
      | nil => simp [bankFrame,guard,dstOk,ext] at ok
      | cons id bs => exact shape id.toNat bs (by simpa [bankFrame,guard,dstOk,ext] using ok)
    · exact shape (kind%16) args (by simpa [bankFrame,guard,dstOk,ext] using ok)
  · simp [bankFrame,guard,dstOk,failure] at ok

theorem bank_not_batch (dst kind : Nat) (args : Bytes) (b : ReleaseBatch.Batch)
    (rest : Bytes) : ReleaseControl.bankFrame dst kind args ≠ some (.special (.batch b) rest) := by
  intro got
  obtain ⟨_,_,hit⟩ := bank_shape got
  contradiction

private def admitted (d : Directory) (h : UInt8) (tail rest : Bytes) : Atom → Prop
  | .call id => id < d.routines.length
  | .batch b => ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) tail =
      some (b,rest)
  | .bank dst kind id age =>
    ∃ k bs, tail = k :: bs ∧ dst = h.toNat % 16 ∧ kind = k.toNat ∧
      (0x40 ≤ kind ∧ kind ≤ 0xa6) ∧
      bankFrame dst kind bs = some (.special (.bank dst kind id age) rest)
  | .ordinary .. => False

/-- One pass through the successful frame distinguishes both kinds of
routine invocation from a bank access with a similar operand prefix. -/
private theorem admission (d : Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (a : Atom)
    (got : ReleaseControl.frame d definition loops h tail = some (.special a rest)) :
    admitted d h tail rest a := by
  unfold ReleaseControl.frame at got
  by_cases call : h = 0x5c <;> simp only [call, if_true, if_false] at got
  · cases tail with
    | nil => simp at got
    | cons id args =>
      by_cases valid : id.toNat < d.routines.length
      · simp [Option.bind_eq_some_iff] at got
        obtain ⟨_,_,rfl,rfl⟩ := got
        exact valid
      · simp [guard, valid, failure] at got
  by_cases batch : h = 0x5d <;> simp only [batch, if_true, if_false] at got
  · simp only [bind,Option.bind_eq_some_iff] at got
    obtain ⟨_,_,⟨b,after⟩,read,hit⟩ := got
    cases hit
    exact read
  by_cases cond : h = 0x53 <;> simp only [cond,if_true,if_false] at got
  · simp [Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  split at got
  · simp [bind, Option.bind_eq_some_iff] at got
  · cases tail with
    | nil => contradiction
    | cons k args =>
      dsimp only at got
      split at got
      · cases got
      split at got
      · rename_i range
        obtain ⟨_,_,rfl⟩ := bank_shape got
        exact ⟨k,args,rfl,rfl,rfl,by simpa using range,got⟩
      · simp [bind, Option.bind_eq_some_iff] at got

/-- Only banks, batches and routine calls can use a special frame. -/
theorem no_special_ordinary {d : Directory} {definition : Bool} {loops : Nat}
    {h k : UInt8} {tail args rest : Bytes}
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.ordinary k args) rest)) :
    False :=
  admission d definition loops h tail rest _ got

/-- The unread suffix fixes the exact extent of the operand span. -/
theorem ordinary_bytes {d : Directory} {definition : Bool} {loops : Nat}
    {h : UInt8} {tail args rest : Bytes}
    (got : ReleaseControl.frame d definition loops h tail = some (.ordinary (.op args rest))) :
    tail.take (tail.length - rest.length) = args := by
  have part : tail = args ++ rest := ReleaseControl.frame_parts _ _ _ _ _ _ got
  rw [part]
  simp

theorem bank_wire {d : Directory} {definition : Bool} {loops : Nat}
    {h : UInt8} {tail rest : Bytes} {dst kind id age}
    (got : frame d definition loops h tail = some (.special (.bank dst kind id age) rest)) :
    ∃ k bs, tail = k :: bs ∧ dst = h.toNat % 16 ∧ kind = k.toNat ∧
      (0x40 ≤ kind ∧ kind ≤ 0xa6) ∧
      bankFrame dst kind bs = some (.special (.bank dst kind id age) rest) :=
  admission d definition loops h tail rest _ got

theorem call_bound (d : Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (id : Nat)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.call id) rest)) :
    id < d.routines.length :=
  admission d definition loops h tail rest _ got

/-- Every successful batch frame comes from the original post-header bytes.
The execution replay can therefore reuse the immutable C payload. -/
theorem batch_wire (d : Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (b : ReleaseBatch.Batch)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    ReleaseBatch.read d.routines.length d.banks.length (520000-d.bankBytes) tail =
      some (b,rest) :=
  admission d definition loops h tail rest _ got

end RegScript.ReleaseControl
