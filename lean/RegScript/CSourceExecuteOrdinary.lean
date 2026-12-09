import RegScript.CSourceMixedWalk
import RegScript.CSourceExecuteControlWire

namespace RegScript.CSource.ExecuteControl
open VM Wire MixedExec Native Native.Execute

/-- The continuation of a successful ordinary header uses its reader's
absolute position and leaves all enclosing control frames in place. -/
def ordinary (e : Env σ) (c : Step.State (MixedExec.State σ)) : Option (Step.State (MixedExec.State σ)) := do
  let ord := if c.inLoop then some c.ordinal else none
  let next ← headerCall e (sync c) ord
  return {c with pos := next.code.pos.toUInt64, payload := next}

private theorem spec_op (ctx : Context) (select : Machine → Option Machine) (ords : List Nat)
    (pc : Nat) (op : Instruction) (m : Machine) :
    Walker.stepWithSite select ctx ords pc op.header op.args m =
      (if op.header.toNat / 16 = 11 then policy ctx ⟨[],0,ords⟩ pc (op.header.toNat % 16) op.args m
       else base ctx ords.head? op.header op.args m) := by
  unfold Walker.stepWithSite
  split
  · rename_i pol
    have other : op.args ≠ [0x1b,0xff] ∧ ∀ r, op.args ≠ [0x1b,0xfe,r] := by
      rcases op with ⟨h, args, sup⟩
      change h.toNat / 16 = 11 at pol
      cases sup with
      | byte _ fam => rcases fam with f | f <;> omega
      | policy kind args fam sup =>
        have ne : kind ≠ 0x1b := fun eq => sup.ordinary.2.2 (congrArg UInt8.toNat eq)
        simp [ne]
      | sigSite sel _ direct _ => simp [direct]
      | _ => omega
    split <;> first | rfl | exact False.elim (other.1 (by assumption)) | exact False.elim (other.2 _ (by assumption))
  · exact Walker.atom_eq ..

private theorem native_op (ctx : Context) (wire : Bytes) (s : Native.Execute.State) (vm : Machine)
    (inside : s.pc ≠ s.limit) (op : Instruction) (rest : Bytes)
    (bytes : rangeBytes wire s.pc s.limit = op.header :: (op.args ++ rest)) :
    executionStep ctx wire (s,vm) =
      (execInstr ctx ⟨[],0,s.ordinals⟩ (.op s.pc op.header op.args) vm).map
        (fun next => Sum.inr ({s with pc := s.pc + 1 + op.args.length}, next)) := by
  unfold executionStep
  change (if s.pc = s.limit then _ else match rangeBytes wire s.pc s.limit with
    | [] => none | _ :: _ => _) = _
  rw [if_neg inside, bytes]
  simp only [CHeader.fromAction_eq, framed, execInstr]
  cases vm.debit 1 with
  | none => rfl
  | some paid =>
    simp only [bind, Option.bind_some, spec_op]
    rw [Option.map_eq_bind]
    rfl

theorem ordinary_eq_of_len (e : Env σ) {c : Step.State (MixedExec.State σ)}
    {s : Native.Execute.State} {max budget : Nat} (rep : Rep c s)
    (good : Valid e c.payload max budget) (small : budget < 2^32)
    (live : (window c).Live e.program max) (narrow : max < 2^32)
    (op : Instruction) (rest : Bytes)
    (bytes : rangeBytes e.program s.pc s.limit = op.header :: (op.args ++ rest))
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag)
    (len : ∀ t, headerCall e (sync c) (if c.inLoop then some c.ordinal else none) = some t →
      t.code.len = (window c).len) :
    Option.Rel (fun c out => ∃ t, out = Sum.inr t ∧ Related e max budget c t)
      (ordinary e c) (executionStep e.ctx e.program (s,view e c.payload)) := by
  let ord := if c.inLoop then some c.ordinal else none
  have input : (window c).unread e.program = op.header :: (op.args ++ rest) := by
    simpa [window, Reader.unread, rangeBytes, rep.fields.1, rep.fields.2.1] using bytes
  have before := Reader.unread_length live
  rw [input] at before
  simp only [List.length_cons, List.length_append, window] at before
  have inside : s.pc ≠ s.limit := by rw [rep.fields.1,rep.fields.2.1]; omega
  have eq := MixedExec.header_eq e (sync c) op ⟨[],0,s.ordinals⟩ ord rep.fields.2.2.symm
    s.pc rest (sync_valid e c good live) small input faithful
  rw [native_op e.ctx e.program s _ inside op rest bytes]
  unfold ordinary
  change Option.Rel _ ((headerCall e (sync c) ord).bind _) _
  cases ran : headerCall e (sync c) ord with
  | none =>
    rw [ran] at eq
    cases spec : execInstr e.ctx ⟨[],0,s.ordinals⟩ (.op s.pc op.header op.args) (view e (sync c)) <;>
      rw [spec] at eq
    · change Option.Rel _ none ((execInstr _ _ _ (view e (sync c))).map _)
      rw [spec]; exact .none
    · cases eq
  | some next =>
    rw [ran] at eq
    cases spec : execInstr e.ctx ⟨[],0,s.ordinals⟩ (.op s.pc op.header op.args) (view e (sync c)) <;>
      rw [spec] at eq
    · cases eq
    · cases eq with
      | some post =>
        obtain ⟨suffix, valid, same⟩ := post
        have after := Reader.unread_length valid.1
        rw [suffix, len _ ran] at after
        have bound := valid.1.cursor
        have fits := valid.1.fits
        have lim := len _ ran
        change next.code.len = c.limit.toNat at lim
        change rest.length = c.limit.toNat - next.code.pos at after
        have start := live.cursor
        change c.pos.toNat ≤ c.limit.toNat at start
        have pc : next.code.pos = s.pc + 1 + op.args.length := by rw [rep.fields.1]; omega
        have native : next.code.pos.toUInt64.toNat = next.code.pos :=
          UInt64.toNat_ofNat_of_lt' (by change next.code.pos < 2^64; omega)
        change Option.Rel _ (some _) ((execInstr _ _ _ (view e (sync c))).map _)
        rw [spec]
        refine .some ⟨_, rfl, ?_, valid, same⟩
        have repNext := rep.advance next.code.pos.toUInt64 next
        rw [native] at repNext
        rwa [← pc]

end RegScript.CSource.ExecuteControl
