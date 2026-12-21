import RegScript.CSourceMixedExec
import RegScript.CSourceSigSite
import RegScript.CSourcePolicyExecFrame
import RegScript.CSourceScanHeader
import RegScript.CSource.Walk.Evaluation
import RegScript.ScanPrefix

namespace RegScript.CSource.MixedExec
open VM Wire Driver Native.Execute

/-- Enter the ordinary base or policy handler from the execution arm of
walk_header. The preflight scanner excludes upgrade markers from this path. -/
def dispatch (e : Env σ) (s : State σ) (h : UInt8) (ord : Option UInt8) : Option (State σ) := do
  match ScanHeader.policyDest? h with
  | some dst =>
    let (kind, code) ← Reader.byte? e.program s.code
    guard (¬ (dst ≠ 0 ∧ requiresZero kind = true))
    guard (kind.toNat ≠ ifKind)
    if kind.toNat = cEnumValue! "P_SIGSITE" then SigSite.scalar e {s with code} ord
    else PolicyExec.call e {s with code} ord dst kind
  | none =>
    guard (ScanHeader.isBase h)
    body e s h ord

def headerCall (e : Env σ) (s : State σ) (ord : Option UInt8) : Option (State σ) := do
  let (h, code) ← Reader.byte? e.program s.code
  let (ok, paid) ← Charge.debit ScanHeader.dispatchCost s.work
  guard ok
  dispatch e {s with code, work := paid} h ord

/-- Operand encodings whose physical execution and wire framing agree. -/
inductive Supported (header : UInt8) : Bytes → Prop where
  | byte (n : UInt8) (family : Family header) : Supported header [n]
  | equal (enc : VerifyEqual.Encoding) (family : header.toNat / 16 = 12)
      (ordinary : header ≠ 0xcf) : Supported header enc.bytes
  | joinBits (hs ls shift width : UInt8) (family : header.toNat / 16 = 4) :
      Supported header [hs, ls, shift, width]
  | digits (sel off width count : UInt8) (family : header.toNat / 16 = 9) :
      Supported header [sel, off, width, count]
  | slice (flags start size width : UInt8) (family : header.toNat / 16 = 3) :
      Supported header [flags, start, size, width]
  | path (p i mode packed sel : UInt8) (family : header.toNat / 16 = 7) :
      Supported header [p,i,mode,packed,sel]
  | chain (src addr stop packed count : UInt8) (sels : Bytes) (size : sels.length = count.toNat)
      (family : header.toNat / 16 = 14) : Supported header (src :: addr :: stop :: packed :: count :: sels)
  | hash (width count : UInt8) (sels : Bytes) (size : sels.length = count.toNat)
      (family : header.toNat / 16 = 1) : Supported header (width :: count :: sels)
  | join (count : UInt8) (sels : Bytes) (size : sels.length = count.toNat) (family : header.toNat / 16 = 6) :
      Supported header (count :: sels)
  | sumAbs (sel pivot width : UInt8) (family : header.toNat / 16 = 10) :
      Supported header [sel, pivot, width]
  | sigSite (sel : UInt8) (headerEq : header = 0xb0) (direct : sel ≠ 0xff) (save : sel ≠ 0xfe) :
      Supported header [0x1b, sel]
  | policy (kind : UInt8) (args : Bytes) (family : header.toNat / 16 = 11)
      (op : PolicyExec.Supports (header.toNat % 16) kind args) : Supported header (kind :: args)

structure Instruction where
  header : UInt8
  args : Bytes
  supported : Supported header args

def wire : List Instruction → Bytes
  | [] => []
  | op :: ops => op.header :: (op.args ++ wire ops)

def code (offset : Nat) : List Instruction → List Instr
  | [] => []
  | op :: ops => .op offset op.header op.args :: code (offset + 1 + op.args.length) ops

theorem framed (op : Instruction) (tail : Bytes) :
    frame op.header (op.args ++ tail) = some (.op op.args tail) := by
  rcases op with ⟨h, args, sup⟩
  cases sup with
  | byte n fam =>
    rcases fam with f | f <;> simp [frame, f, fixed, span]
  | equal enc fam ok =>
    cases enc with
    | selected sel ne => simp [VerifyEqual.Encoding.bytes, frame, fam, ok, ne, fixed, span]
    | literal n v len =>
      have eq := span_append (255 :: n :: v) tail (2+n.toNat) (by simp [len]; omega)
      simpa [VerifyEqual.Encoding.bytes, frame, fam, ok, fixed] using
        (show (do let (a,b) ← span (2+n.toNat) ((255 :: n :: v) ++ tail)
                  pure (Frame.op a b)) = some (.op (255 :: n :: v) tail) from by rw [eq]; rfl)

  | joinBits hs ls shift width fam => simp [frame, fam, fixed, span]
  | digits sel off width count fam => simp [frame, fam, fixed, span]
  | slice flags start size width fam => simp [frame, fam, fixed, span]
  | path p i mode packed sel fam => simp [frame, fam, fixed, span]
  | chain src addr stop packed count sels size fam =>
    have eq := span_append (src :: addr :: stop :: packed :: count :: sels) tail (5 + count.toNat) (by simp [size]; omega)
    simp [frame, fam, vector, fixed, List.cons_append] at eq ⊢
    rw [eq]; rfl
  | hash width count sels size fam =>
    have eq := span_append (width :: count :: sels) tail (2 + count.toNat) (by simp [size]; omega)
    simp [frame, fam, vector, fixed, List.cons_append] at eq ⊢
    rw [eq]; rfl
  | join count sels size fam =>
    have eq := span_append (count :: sels) tail (1 + count.toNat) (by simp [size, Nat.add_comm])
    simp [frame, fam, vector, fixed, List.cons_append] at eq ⊢
    rw [eq]; rfl
  | sumAbs sel pivot width fam => simp [frame, fam, fixed, span]
  | sigSite sel hdr direct save =>
    subst h
    change frame 0xb0 ((0x1b :: sel :: []) ++ tail) = some (.op [0x1b,sel] tail)
    simp [frame, policyFrame, fixed, span, save]
  | policy kind args fam op => exact op.framed h fam rfl tail

/-- All ordinary base families bypass the policy and marker arms in walk_header. -/
theorem base_route (h : UInt8) (base : h.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14]) (ok : h ≠ 0xcf) :
    ScanHeader.policyDest? h = none ∧ ScanHeader.isBase h = true ∧ h.toNat / 16 ≠ 11 := by
  have tab : ∀ i : Fin 256, i.val.toUInt8.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14] →
      i.val.toUInt8 ≠ 0xcf → ScanHeader.policyDest? i.val.toUInt8 = none ∧
        ScanHeader.isBase i.val.toUInt8 = true ∧ i.val.toUInt8.toNat / 16 ≠ 11 := by decide +kernel
  simpa using tab ⟨h.toNat,h.toNat_lt⟩ (by simpa using base) (by simpa using ok)

private theorem operands_eq (e : Env σ) (s : State σ) (op : Instruction) (ord : Option UInt8)
    (f : ExecFrame) (pc : Nat) (ordinal : f.ordinals.head? = ord.map UInt8.toNat)
    (tail : Bytes) {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32)
    (input : s.code.unread e.program = op.args ++ tail)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    Option.Rel (PolicyExec.Post e tail max budget) (dispatch e s op.header ord)
      (if op.header.toNat / 16 = 11 then policy e.ctx f pc (op.header.toNat % 16) op.args (view e s)
       else base e.ctx f.ordinals.head? op.header op.args (view e s)) := by
  rcases op with ⟨h, args, sup⟩
  change s.code.unread e.program = args ++ tail at input
  simp only
  have ordinary {args : Bytes} (fam : h.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14]) (ok : h ≠ 0xcf)
      (eq : Option.Rel (PolicyExec.Post e tail max budget) (body e s h ord)
        (base e.ctx (ord.map UInt8.toNat) h args (view e s))) :
      Option.Rel (PolicyExec.Post e tail max budget) (dispatch e s h ord)
        (if h.toNat / 16 = 11 then policy e.ctx f pc (h.toNat % 16) args (view e s)
         else base e.ctx f.ordinals.head? h args (view e s)) := by
    obtain ⟨r, b, ne⟩ := base_route h fam ok
    simp [dispatch, r, b, ne, ordinal, guard]; exact eq
  cases sup with
  | byte n fam =>
    apply ordinary
    · rcases fam with z | z <;> simp [z]
    · intro same; subst h; rcases fam with bad | bad <;> contradiction
    · exact byte_body_eq e s h n tail fam good small input faithful ord
  | equal enc fam ok => exact ordinary (by simp [fam]) ok (equal_body_eq e s ord h enc tail fam good small input)
  | joinBits hs ls shift width fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    have route : BaseExec.route (h.toNat / 16) = .helper .joinBits := by rw [fam]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route]
    exact BaseValue.joinBits_eq e.fetch e s e.sized ord h hs ls shift width fam tail good input
  | digits sel off width count fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    have route : BaseExec.route (h.toNat / 16) = .helper .digits := by rw [fam]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route]
    exact BaseValue.digits_eq e.fetch e s e.sized ord h sel off width count fam tail good small input
  | slice flags start size width fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    have route : BaseExec.route (h.toNat / 16) = .helper .slice := by rw [fam]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route]
    exact BaseValue.slice_eq e s ord h flags start size width fam tail good small input
  | path p i mode packed sel fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    simp only [body, ScanHeader.baseArgs_eq, fam]
    exact HashExec.path_eq e s ord h p i mode packed sel fam tail good small input
  | chain src addr stop packed count sels size fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    simp only [body, ScanHeader.baseArgs_eq, fam]
    exact HashExec.chain_eq e s ord h src addr stop packed count sels fam tail good small size input
  | hash width count sels size fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    simp only [body, ScanHeader.baseArgs_eq, fam]
    exact HashExec.vector_eq e s ord h width count sels fam tail good small size input
  | join count sels size fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    have route : BaseExec.route (h.toNat / 16) = .helper .join := by rw [fam]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route]
    exact BaseValue.join_eq e s ord h count sels fam tail good small size input
  | sumAbs sel pivot width fam =>
    apply ordinary (by simp [fam]) (by intro same; subst h; contradiction)
    have route : BaseExec.route (h.toNat / 16) = .helper .sumAbs := by rw [fam]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route]
    exact BaseValue.sumAbs_eq e.fetch e s e.sized ord h sel pivot width fam tail good small input
  | sigSite sel hdr direct save =>
    subst h
    obtain ⟨read, live, suffix⟩ := BaseValue.advance good.1 input
    have good' : Valid e {s with code := s.code.skip 1} max budget := ⟨live,good.2⟩
    have eq := SigSite.scalar_eq e {s with code := s.code.skip 1} ord f pc sel direct save tail good' suffix ordinal
    change Option.Rel _ (dispatch e s 0xb0 ord) (policy e.ctx f pc 0 [0x1b, sel] (view e s))
    simp only [dispatch, read, bind, Option.bind_some, guard]
    exact eq
  | policy kind args fam op =>
    obtain ⟨zero, ctrl, site⟩ := op.ordinary
    obtain ⟨read, live, suffix⟩ := BaseValue.advance good.1 input
    have next : Valid e {s with code := s.code.skip 1} max budget := ⟨live,good.2⟩
    have src := PolicyExec.call_eq e {s with code := s.code.skip 1} ord f pc _ kind args tail op
      next small suffix ordinal.symm
    have plain : kind.toNat ≠ ifKind := ctrl
    simp only [dispatch, ScanHeader.policyDest_eq h fam, read, bind, Option.bind_some,
      guard, if_pos zero, if_pos plain, if_neg site, pure, fam, ↓reduceIte]
    exact src

theorem header_eq (e : Env σ) (s : State σ) (op : Instruction)
    (f : ExecFrame) (ord : Option UInt8) (ordinal : f.ordinals.head? = ord.map UInt8.toNat)
    (pc : Nat) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32)
    (input : s.code.unread e.program = op.header :: (op.args ++ tail))
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next max budget ∧ view e next = vm)
      (headerCall e s ord) (execInstr e.ctx f (.op pc op.header op.args) (view e s)) := by
  have bytes := PolicyRead.byte_step good.1
  rw [input] at bytes
  have rest := Reader.unread_skip s.code 1 e.program
  rw [input] at rest
  have room : 1 ≤ s.code.len - s.code.pos := by rw [← Reader.unread_length good.1, input]; simp
  have rc := Reader.skip_live good.1 room
  have one : ScanHeader.dispatchCost = 1 := rfl
  simp only [headerCall, bytes, guard, bind, pure, one,
    execInstr]
  by_cases funded : 1 ≤ s.work.remaining.toNat
  · obtain ⟨paid, debited, spent, remaining⟩ := Charge.debit_accounting s.work 1 (by
      have := good.2.2.2.2.1; omega) funded
    rw [debited]
    have g : Valid e {s with code := s.code.skip 1, work := paid} max budget :=
      ⟨rc, good.2.1, good.2.2.1, good.2.2.2.1,
       by change paid.spent.toNat + paid.remaining.toNat = budget; have := good.2.2.2.2.1; omega,
       good.2.2.2.2.2⟩
    have step := operands_eq e {s with code := s.code.skip 1, work := paid} op ord f pc ordinal tail
      g small (by exact rest) faithful
    have eq : (view e s).debit 1 = some (view e {s with code := s.code.skip 1, work := paid}) := by
      simp [Machine.debit, view, BaseExec.machine, Native.Store.view, funded, remaining]
    simp [eq]
    exact step
  · simp [Charge.debit_eq, Nat.lt_of_not_ge funded, Machine.debit, view, BaseExec.machine,
      Native.Store.view, funded, failure]

private def walker (s : State σ) (scratch : Driver.Scratch) : Step.State (State σ) :=
  ⟨s.code.pos.toUInt64, s.code.len.toUInt64, 0, 0, scratch, false, 0,
   ⟨0, fun _ => none, fun _ => none, fun _ => none, 0, 0⟩, s⟩

private def helpers (e : Env σ) (ord : Option UInt8) : Step.Helpers (State σ) where
  header := fun _ current => some <| match headerCall e current.payload ord with
    | some next => (.complete, walker next current.slots)
    | none => (.invalid, current)
  nextRepeat := fun _ _ _ => none

/-- Each transition executes the imported walk_step. At an active header
its callee is the source base arm and at EOF there are no pending frames. -/
def step (e : Env σ) (ord : Option UInt8) (scratch : Driver.Scratch) (s : State σ) : Status × State σ :=
  match Step.call ⟨false, false⟩ (helpers e ord) (walker s scratch) with
  | some (tag, next) => (tag, next.payload)
  | none => (.invalid, s)

private theorem step_empty (e : Env σ) (ord : Option UInt8) (s : State σ) (scratch : Driver.Scratch)
    {max : Nat} (code : s.code.Live e.program max) (atEnd : s.code.unread e.program = []) :
    step e ord scratch s = (.complete, s) := by
  have len := Reader.unread_length code
  rw [atEnd] at len
  have pos : s.code.pos = s.code.len := by have := code.cursor; simp at len; omega
  unfold step
  rw [Step.call_complete _ _ _ (by simp [walker, pos]) rfl]
  rfl

private theorem step_header (e : Env σ) (ord : Option UInt8) (s : State σ) (scratch : Driver.Scratch)
    {max : Nat} (backed : s.code.Live e.program max) (abi : max < 2^64)
    (inside : s.code.unread e.program ≠ []) :
    step e ord scratch s = (match headerCall e s ord with | some next => (.more, next) | none => (.invalid, s)) := by
  have width := Reader.unread_length backed
  have pos : s.code.pos < s.code.len := by
    cases h : s.code.unread e.program <;> simp [h] at inside width <;> omega
  have lt : s.code.pos < 2^64 := by have := backed.fits; omega
  have lt' : s.code.len < 2^64 := Nat.lt_of_le_of_lt backed.fits abi
  have diff : (walker s scratch).pos ≠ (walker s scratch).limit := fun eq => by
    have := congrArg UInt64.toNat eq
    simp [walker, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' lt, UInt64.toNat_ofNat_of_lt' lt'] at this
    omega
  unfold step
  rw [Step.call_header _ _ _ diff]
  cases h : headerCall e s ord <;> simp [helpers, walker, h]

/-- A bounded execution of the source driver. Every completed ordinary
instruction consumes bytes, so the public byte length plus one also
covers the terminal call at EOF. -/
def execute (e : Env σ) (ord : Option UInt8) (scratch : Driver.Scratch) : Nat → State σ → Option (State σ)
  | 0, _ => none
  | k+1, s => match step e ord scratch s with
    | (.more, next) => execute e ord scratch k next
    | (.complete, next) => some next
    | _ => none

/-- An arbitrary number of mixed instructions, starting anywhere inside a
backed program allocation. All intermediate machines are physical, including
register/stack writes, cached host results and both work counters. -/
theorem run_program (e : Env σ) (scratch : Driver.Scratch) (ops : List Instruction)
    (s : State σ) (f : ExecFrame) (ord : Option UInt8) (ordinal : f.ordinals.head? = ord.map UInt8.toNat)
    (pc : Nat) {max budget fuel : Nat} (enough : ops.length < fuel)
    (good : Valid e s max budget) (narrow : max < 2^64) (small : budget < 2^32)
    (starts : s.code.unread e.program = wire ops)
    (faithful : ∀ site flag, (e.host site flag).map Subtype.val = e.ctx.sighash site.toNat flag) :
    ∃ out, WalksTo (asWalkStep (step e ord scratch)) s out ∧ execute e ord scratch fuel s = out.map Prod.snd ∧
      Option.Rel (fun final vm => final.1 = .complete ∧
        Valid e final.2 max budget ∧ view e final.2 = vm)
        out (execCode e.ctx f (code pc ops) (view e s)) := by
  induction ops generalizing s pc fuel with
  | nil =>
    have done_ := step_empty e ord s scratch good.1 starts
    cases fuel with
    | zero => omega
    | succ fuel => exact ⟨some (.complete, s), .complete (by simp [asWalkStep, done_]),
        by simp [execute, done_], .some ⟨rfl, good, rfl⟩⟩
  | cons op ops ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have one := header_eq e s op f ord ordinal pc (wire ops) good small starts faithful
      have inside : s.code.unread e.program ≠ [] := by simp [starts, wire]
      have dispatch := step_header e ord s scratch good.1 narrow inside
      simp only [code, execCode]
      cases actual : headerCall e s ord with
      | none =>
        rw [actual] at one dispatch
        cases spec : execInstr e.ctx f (.op pc op.header op.args) (view e s) <;> rw [spec] at one
        · exact ⟨none, .invalid (by simp [asWalkStep, dispatch]), by simp [execute, dispatch], .none⟩
        · cases one
      | some next =>
        rw [actual] at one dispatch
        cases spec : execInstr e.ctx f (.op pc op.header op.args) (view e s) <;> rw [spec] at one
        · cases one
        · cases one with
          | some rel =>
            obtain ⟨bytes, valid, rfl⟩ := rel
            obtain ⟨out, runs, ran, eq⟩ := ih next (pc+1+op.args.length) (fuel := fuel) (by simpa using enough) valid bytes
            exact ⟨out, .more (by simp [asWalkStep, dispatch]) runs, by simpa [execute, dispatch] using ran, eq⟩

end RegScript.CSource.MixedExec
