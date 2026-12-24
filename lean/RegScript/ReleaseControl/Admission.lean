import RegScript.ReleasePartitions

namespace RegScript.ReleaseControl

theorem bank_shape {bindings : Bytes} {dst kind : Nat} {args : Bytes} {atom : Atom} {rest : Bytes}
    (ok : ReleaseControl.bankFrame bindings dst kind args = some (.special atom rest)) :
    ∃ id age, atom = .bank dst kind id age := by
  have shape (id : Nat) (bs : Bytes)
      (parsed : bankBody bindings dst kind id bs ReleaseBatch.u32 = some (.special atom rest)) :
      ∃ id age, atom = .bank dst kind id age := by
    simp only [bankBody] at parsed
    split at parsed
    · split at parsed
      · split at parsed
        · split at parsed <;> cases parsed
          exact ⟨_,_,rfl⟩
        · split at parsed
          · simp only [bind,Option.bind_eq_some_iff] at parsed
            obtain ⟨⟨_,_⟩,_,⟨_,_⟩,_,_,_,result⟩ := parsed
            cases result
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

theorem bank_not_batch {bindings : Bytes} (dst kind : Nat) (args : Bytes) (b : ReleaseBatch.Batch)
    (rest : Bytes) : ReleaseControl.bankFrame bindings dst kind args ≠ some (.special (.batch b) rest) := by
  intro got
  obtain ⟨_,_,hit⟩ := bank_shape got
  contradiction

private def admitted (d : Directory) (definition : Option Nat) (h : UInt8) (tail rest : Bytes) : Atom → Prop
  | .call dir => dir.target.id < d.routines.length ∧ dir.banks = d.cursorBanks ∧
      callMarker d definition dir.target.id = false ∧
      ReleaseBatch.record (arities d) d.cursorBanks.length tail = some (dir.target,rest)
  | .batch b => ReleaseBatch.read (arities d) d.cursorBanks (callMarker d definition) tail =
      some (.parsed b rest)
  | .bank dst kind id age =>
    ∃ k bs, tail = k :: bs ∧ dst = h.toNat % 16 ∧ kind = k.toNat ∧
      (0x40 ≤ kind ∧ kind ≤ 0xa6) ∧
      bankFrame d.cursorBanks dst kind bs = some (.special (.bank dst kind id age) rest)
  | .ordinary .. => False

/-- One pass through the successful frame distinguishes both kinds of
routine invocation from a bank access with a similar operand prefix. -/
private theorem admission (d : Directory) (definition : Option Nat) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (a : Atom)
    (got : ReleaseControl.frame d definition loops h tail = some (.special a rest)) :
    admitted d definition h tail rest a := by
  unfold ReleaseControl.frame at got
  by_cases call : h = 0x5c ∨ h = 0x5e <;> simp only [call, if_true, if_false] at got
  · rcases direct_shape got with bad | ⟨dir,_,hit,admit⟩
    · contradiction
    cases hit
    exact admit
  by_cases batch : h = 0x5d <;> simp only [batch, if_true, if_false] at got
  · rcases batch_shape got with bad | ⟨b,_,hit,read⟩
    · contradiction
    cases hit
    exact read
  by_cases cond : h = 0x53 <;> simp only [cond,if_true,if_false] at got
  · simp [Option.bind_eq_some_iff] at got
  iterate 8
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
theorem no_special_ordinary {d : Directory} {definition : Option Nat} {loops : Nat}
    {h k : UInt8} {tail args rest : Bytes}
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.ordinary k args) rest)) :
    False :=
  admission d definition loops h tail rest _ got

/-- The unread suffix fixes the exact extent of the operand span. -/
theorem ordinary_bytes {d : Directory} {definition : Option Nat} {loops : Nat}
    {h : UInt8} {tail args rest : Bytes}
    (got : ReleaseControl.frame d definition loops h tail = some (.ordinary (.op args rest))) :
    tail.take (tail.length - rest.length) = args := by
  have part : tail = args ++ rest := ReleaseControl.frame_parts _ _ _ _ _ _ got
  rw [part]
  simp

theorem bank_wire {d : Directory} {definition : Option Nat} {loops : Nat}
    {h : UInt8} {tail rest : Bytes} {dst kind id age}
    (got : frame d definition loops h tail = some (.special (.bank dst kind id age) rest)) :
    ∃ k bs, tail = k :: bs ∧ dst = h.toNat % 16 ∧ kind = k.toNat ∧
      (0x40 ≤ kind ∧ kind ≤ 0xa6) ∧
      bankFrame d.cursorBanks dst kind bs = some (.special (.bank dst kind id age) rest) :=
  admission d definition loops h tail rest _ got

theorem call_bound (d : Directory) (definition : Option Nat) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (dir : Direct)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.call dir) rest)) :
    dir.target.id < d.routines.length :=
  (admission d definition loops h tail rest _ got).1

theorem call_wire {d : Directory} {definition : Option Nat} {loops : Nat}
    {h : UInt8} {tail rest : Bytes} {dir : Direct}
    (got : frame d definition loops h tail = some (.special (.call dir) rest)) :
    dir.banks = d.cursorBanks ∧ callMarker d definition dir.target.id = false ∧
      ReleaseBatch.record (arities d) d.cursorBanks.length tail = some (dir.target,rest) :=
  (admission d definition loops h tail rest _ got).2

/-- Every successful batch frame comes from the original post-header bytes.
The execution replay can therefore reuse the immutable C payload. -/
theorem batch_wire (d : Directory) (definition : Option Nat) (loops : Nat)
    (h : UInt8) (tail rest : Bytes) (b : ReleaseBatch.Batch)
    (got : ReleaseControl.frame d definition loops h tail = some (.special (.batch b) rest)) :
    ReleaseBatch.read (arities d) d.cursorBanks (callMarker d definition) tail =
      some (.parsed b rest) :=
  admission d definition loops h tail rest _ got

end RegScript.ReleaseControl
