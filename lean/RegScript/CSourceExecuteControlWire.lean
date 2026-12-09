import RegScript.CSourceExecuteControlHeader

namespace RegScript.CSource.ExecuteControl
open Driver Step Native Native.Execute VM MixedExec Wire

private theorem never_fixed_loop (n : Nat) (wire : Bytes) (count : UInt8) (body rest : Bytes) :
    fixed n wire ≠ some (.loop count body rest) := by
  rw [CPolicyFrame.fixed_prefix]
  split <;> simp

private theorem never_policy_loop (fmt : Nat) (kind count : UInt8) (args body rest : Bytes) :
    CPolicyFrame.framed fmt kind args ≠ some (.loop count body rest) := by
  unfold CPolicyFrame.framed
  split <;> first | exact never_fixed_loop _ _ _ _ _ | skip
  · cases VM.readCompact args <;> simp [never_fixed_loop]
  · cases args with
    | nil => simp
    | cons cond sizes => simp [Option.bind_eq_some_iff]
  · cases args with
    | nil => simp
    | cons width args =>
      dsimp only
      split
      · exact never_fixed_loop _ _ _ _ _
      · cases VM.readCompact args with
        | none => simp
        | some p =>
          obtain ⟨id, tail⟩ := p
          simp only [bind, Option.bind_some]
          split <;> simp [never_fixed_loop]
  · simp

theorem loop_length {header count : UInt8} {tail body rest : Bytes}
    (read : frame header tail = some (.loop count body rest)) : body.length < 256 := by
  rw [← CHeader.fromAction_eq] at read
  unfold CHeader.fromAction at read
  split at read
  · contradiction
  · cases read
  · exact False.elim (never_fixed_loop _ _ _ _ _ read)
  · cases tail with
    | nil => contradiction
    | cons n t =>
      cases t with
      | nil => contradiction
      | cons len bytes =>
        simp [Option.bind_eq_some_iff] at read
        obtain ⟨ys, rest', parsed, _, rfl, rfl⟩ := read
        simp [span] at parsed
        rw [← parsed.2.1]
        rw [List.length_take, parsed.1]
        exact len.toNat_lt
  · cases tail with
    | nil => contradiction
    | cons k args => exact False.elim (never_policy_loop _ _ _ _ _ _ read)

/-- Classification of physical wire frames accepted by the two control
handlers. The body length comes from the byte read by REPEAT. -/
def ofFrame : Wire.Frame → Option FrameControl
  | .branch sel width yes no _ => some (.branch sel width yes.length no.length)
  | .loop count body _ => some (.loop count body.length.toUInt8)
  | _ => none

private theorem native_control (ctx : Context) (wire : Bytes) (s : Native.Execute.State) (vm : Machine)
    {h : UInt8} {tail : Bytes} {fr : Wire.Frame} {ctl : FrameControl} (inside : s.pc ≠ s.limit)
    (bytes : rangeBytes wire s.pc s.limit = h :: tail) (parsed : frame h tail = some fr)
    (isControl : ofFrame fr = some ctl) :
    executionStep ctx wire (s,vm) =
      (((vm.debit 1).bind (ctl.proceed s)).map Sum.inr) := by
  unfold executionStep
  change (if s.pc = s.limit then _ else match rangeBytes wire s.pc s.limit with
    | [] => none
    | _ :: _ => _) = _
  rw [if_neg inside, bytes]
  simp only [CHeader.fromAction_eq, parsed]
  cases fr with
  | success | op => contradiction
  | branch sel width yes no rest =>
    cases isControl
    cases vm.debit 1 with
    | none => rfl
    | some paid =>
      simp only [bind, Option.bind_some, FrameControl.proceed]
      by_cases room : ifs s.frames < 32
      · simp only [guard, room, ↓reduceIte, pure, Option.bind_some]
        cases paid.source s.ordinals.head? sel with
        | none => rfl
        | some bytes =>
          cases bytes with
          | nil => rfl
          | cons b bs =>
            by_cases b = 1
            · subst b; cases bs <;> rfl
            · simp_all only [Option.bind_some]; split <;> simp_all
      · simp [guard, room, failure]
  | loop count body rest =>
    cases isControl
    have n := loop_length parsed
    have lower : body.length.toUInt8.toNat = body.length := UInt8.toNat_ofNat_of_lt' n
    cases vm.debit 1 with
    | none => rfl
    | some paid =>
      simp only [bind, Option.bind_some, FrameControl.proceed, lower]
      by_cases ok : loops s.frames < 4 ∧ 2 ≤ count.toNat ∧ 0 < body.length
      · simp only [ok.1, ok.2.1, ok.2.2, decide_true, Bool.and_self, guard, ↓reduceIte, pure,
          Option.bind_some]
        cases paid.debit (units body.length) <;> rfl
      · simp [guard, failure, and_assoc, ok]

/-- A physical control header, including both debit sites and frame setup,
agrees with one iteration of the native executor on the same wire bytes. -/
def header (fetch : Operand.Fetch σ) (e : Env σ) (c : Step.State (MixedExec.State σ)) :
    Option (Step.State (MixedExec.State σ)) := do
  let fr ← ScanHeader.decode e.program (window c)
  let ctl ← ofFrame fr
  charged fetch e c ctl

theorem header_eq (fetch : Operand.Fetch σ) (e : Env σ) (sized : Operand.Sized e.d)
    {c : Step.State (MixedExec.State σ)} {s : Native.Execute.State} {max budget : Nat}
    (rep : Rep c s) (good : Valid e c.payload max budget) (small : budget < 2^32)
    (live : (window c).Live e.program max) (narrow : max < 2^32)
    {h : UInt8} {tail : Bytes} {fr : Wire.Frame} {ctl : FrameControl}
    (bytes : rangeBytes e.program s.pc s.limit = h :: tail) (parsed : frame h tail = some fr)
    (isControl : ofFrame fr = some ctl) :
    Option.Rel (fun c out => ∃ t, out = Sum.inr t ∧ Related e max budget c t)
      (header fetch e c) (executionStep e.ctx e.program (s,view e c.payload)) := by
  have pos := rep.fields.1
  have limit := rep.fields.2.1
  have windowBytes : (window c).unread e.program = h :: tail := by
    simpa [Reader.unread, window, rangeBytes, pos, limit] using bytes
  have size := Reader.unread_length live
  rw [windowBytes] at size
  change (h :: tail).length = c.limit.toNat - c.pos.toNat at size
  have interior : s.pc ≠ s.limit := by simp [pos, limit]; simp at size; omega
  have bound : s.limit < 2^32 := by
    have le := live.fits
    change c.limit.toNat ≤ max at le
    omega
  have decoded := ScanHeader.decode_eq live narrow
  rw [windowBytes] at decoded
  change ScanHeader.decode e.program (window c) = frame h tail at decoded
  rw [native_control e.ctx e.program s _ interior bytes parsed isControl]
  have fits : ctl.fits s := by
    have parts := frame_partitions _ _ _ parsed
    cases fr with
    | success | op => contradiction
    | branch sel width yes no rest =>
      cases isControl
      obtain ⟨pre, plen, part⟩ := parts
      have lens := congrArg List.length part
      simp only [List.length_append, List.length_cons] at lens size
      change s.pc + width + yes.length + no.length ≤ s.limit
      omega
    | loop count body rest =>
      cases isControl
      obtain ⟨pre, plen, part⟩ := parts
      have lens := congrArg List.length part
      simp only [List.length_append, List.length_cons] at lens size
      have byte : body.length.toUInt8.toNat = body.length := UInt8.toNat_ofNat_of_lt' (loop_length parsed)
      change s.pc + 3 + body.length.toUInt8.toNat ≤ s.limit
      omega
  have rel := charged_eq fetch e sized rep good small ctl fits bound
  simp only [header, decoded, parsed, isControl, bind, Option.bind_some]
  generalize ha : charged fetch e c ctl = a at rel ⊢
  generalize hb : ((view e c.payload).debit 1).bind (ctl.proceed s) = b at rel ⊢
  cases rel with
  | none => exact .none
  | some agree => exact .some ⟨_, rfl, agree⟩

end RegScript.CSource.ExecuteControl
