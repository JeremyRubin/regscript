import RegScript.CSourceLayoutRun
import RegScript.CSourceSigSite

namespace RegScript.CSource.SigSite
open VM MixedExec ExecuteControl Driver Native

inductive LayoutForm : UInt8 → Bytes → Prop where
  | here : LayoutForm 0xb0 [0x1b,0xff]
  | save (dst : UInt8) : LayoutForm 0xb0 [0x1b,0xfe,dst]

def isLayout (h : UInt8) (args : Bytes) : Bool :=
  h == 0xb0 && match args with
    | [0x1b,0xff] | [0x1b,0xfe,_] => true
    | _ => false

theorem isLayout_iff (h : UInt8) (args : Bytes) : isLayout h args = true ↔ LayoutForm h args := by
  constructor
  · simp only [isLayout, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨rfl, shape⟩
    split at shape <;> first | exact .here | exact .save _ | contradiction
  · intro form; cases form <;> rfl

private structure LayoutCode where
  width : Nat
  sentinel : Nat
  high : Nat
  middle : Nat
  low : Nat

private def LayoutCode.lines (g : LayoutCode) (parenthesized : Bool) : List String :=
  let literal := toString g.sentinel ++ "U"
  let max32 := if parenthesized then "(" ++ literal ++ ")" else literal
  [
  "    if (selector == SIGSITE_HERE || selector == SIGSITE_SAVE) {",
  "        uint8_t dst = 0;",
  "        _Bool save = selector == SIGSITE_SAVE;",
  "        if (save && (!rs_byte(r, &dst) || dst >= RS_REGISTERS))",
  "            return 0;",
  s!"        if (!debit(m, units(program.len, {g.width})))",
  "            return 0;",
  "        Layout layout = {.offset = offset, .ordinals = ordinals};",
  s!"        if (walk(m, program, 1, &layout) != COMPLETE || layout.result >= {max32})",
  "            return 0;",
  "        site = (uint32_t)layout.result;",
  "        if (save) {",
  "            uint8_t out[] = {(uint8_t)(site >> " ++ toString g.high ++ "), (uint8_t)(site >> " ++
    toString g.middle ++ "), (uint8_t)(site >> " ++ toString g.low ++ "), (uint8_t)site};",
  "            if (!rs_write_value(m, dst, (RsSpan){out, sizeof (out)}))",
  "                return 0;", "        }"]

private def imported : {g : LayoutCode // [false, true].any (fun parens =>
    ((cFunctionLines! "signature_site").drop 5).take 16 == g.lines parens) = true} :=
  ⟨⟨8,4294967295,24,16,8⟩, by decide +kernel⟩

private def bytes (site : UInt32) : Bytes := [
  (site >>> imported.val.high.toUInt32).toUInt8, (site >>> imported.val.middle.toUInt32).toUInt8,
  (site >>> imported.val.low.toUInt32).toUInt8, site.toUInt8]

private theorem bytes_eq (site : UInt32) : bytes site = bigEndian site.toNat 4 := by
  change [(site >>> 24).toUInt8,(site >>> 16).toUInt8,(site >>> 8).toUInt8,site.toUInt8] =
    [(site.toNat >>> 24).toUInt8,(site.toNat >>> 16).toUInt8,(site.toNat >>> 8).toUInt8,site.toNat.toUInt8]
  congr 1 <;> first | rfl | apply UInt8.toNat_inj.mp <;> simp [UInt32.toNat_shiftRight]

private theorem program_units (abi : Charge.SizeABI) (n : Nat) (size : n ≤ 4000000) :
    Charge.spanUnits abi n imported.val.width = units n := by
  have core (w : Nat) (room : 4000008 < 2^w) :
      (((BitVec.ofNat w n + BitVec.ofNat w 8 - BitVec.ofNat w 1) / BitVec.ofNat w 8).toNat) = units n := by
    have a : (BitVec.ofNat w n + BitVec.ofNat w 8).toNat = n + 8 := by
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show n < 2^w by omega),
        Nat.mod_eq_of_lt (show 8 < 2^w by omega), Nat.mod_eq_of_lt (show n+8 < 2^w by omega)]
    have one : (BitVec.ofNat w 1).toNat = 1 := Nat.mod_eq_of_lt (by omega)
    have fits : BitVec.ofNat w 1 ≤ BitVec.ofNat w n + BitVec.ofNat w 8 := by
      change (BitVec.ofNat w 1).toNat ≤ _; rw [one,a]; omega
    rw [BitVec.toNat_udiv,BitVec.toNat_sub_of_le fits,a,one]
    simp [units,Nat.mod_eq_of_lt (show 8 < 2^w by omega)]
  cases abi <;> exact core _ (by decide)

/-- A fresh nested walk owns separate scratch. Initial inactive cells are
indeterminate; query_execution proves that their contents cannot affect
the selected site. -/
private def scratch : Scratch := ⟨fun _ => none,fun _ => none⟩

private def select (s : State σ) (site : UInt32) := {s with cache := Sighash.select s.cache site}

private def finish (e : Env σ) (s : State σ) (dst : Option UInt8) (site : UInt32) : Option (State σ) := do
  let written ← match dst with
    | none => some s
    | some d => BaseValue.put e s s.code d.toNat (bytes site)
  return select written site

private def layoutBody (e : Env σ) (c : Step.State (State σ)) (s : State σ)
    (dst : Option UInt8) : Option (State σ) := do
  let paid ← BaseValue.pay s (Charge.spanUnits e.abi e.program.length imported.val.width)
  let found ← LayoutPass.query e.program scratch c.pos.toUInt32 c.slots.ordinals c.inLoop c.ordinal
  guard (found.toNat < imported.val.sentinel)
  finish e paid dst found.toUInt32

private def readForm (e : Env σ) (r : Reader) : Option (Option UInt8 × Reader) := do
  let (kind,a) ← Reader.byte? e.program r
  guard (kind.toNat = cEnumValue! "P_SIGSITE")
  let (sel,b) ← Reader.byte? e.program a
  if sel.toNat = cEnumValue! "SIGSITE_SAVE" then
    let (d,endHeader) ← Reader.byte? e.program b
    guard (d.toNat < cEnumValue! "RS_REGISTERS")
    return (some d,endHeader)
  else
    guard (sel.toNat = cEnumValue! "SIGSITE_HERE")
    return (none,b)

def layoutHeader (e : Env σ) (c : Step.State (State σ)) : Option (Step.State (State σ)) := do
  let (op,r) ← Reader.byte? e.program (window c)
  guard (op = 0xb0)
  let paid ← BaseValue.pay {c.payload with code := r} ScanHeader.dispatchCost
  let (dst,endHeader) ← readForm e paid.code
  let next ← layoutBody e c {paid with code := endHeader} dst
  return {c with pos := endHeader.pos.toUInt64, payload := next}

private def Save (dst : Option UInt8) (m : Machine) : Option Machine :=
  match dst with
  | none => some m
  | some d => m.write d.toNat (bigEndian m.site 4)

private def Same (e : Env σ) (max budget : Nat) (s : State σ) (m : Machine) : Prop :=
  Valid e s max budget ∧ view e s = m

private theorem move_site (m : Machine) (d : UInt8) (w : UInt32) :
    (m.write d.toNat (bigEndian w.toNat 4)).map (fun v => {v with site := w.toNat}) =
      ({m with site := w.toNat}).write d.toNat (bigEndian w.toNat 4) := by
  unfold Machine.write
  by_cases reg : d.toNat < 15 <;>
    simp [guard,reg,bigEndian] <;> split <;> rfl

private theorem finish_eq (e : Env σ) (s : State σ) {max budget : Nat} (good : Valid e s max budget)
    (dst : Option UInt8) (site : UInt32) :
    Option.Rel (Same e max budget) (finish e s dst site) (Save dst {view e s with site := site.toNat}) := by
  cases dst with
  | none => exact .some (select_valid good site)
  | some d =>
    unfold finish Save
    dsimp only
    rw [bytes_eq, ← move_site]
    have put := BaseValue.put_eq e s s.code d.toNat (bigEndian site.toNat 4) good good.1 rfl
    generalize ha : BaseValue.put e s s.code d.toNat (bigEndian site.toNat 4) = a at put ⊢
    generalize hb : (view e s).write d.toNat (bigEndian site.toNat 4) = b at put ⊢
    cases put with
    | none => exact .none
    | some post =>
      obtain ⟨_, valid, rfl⟩ := post
      exact .some (select_valid valid site)

private theorem layoutBody_eq (e : Env σ) {c : Step.State (State σ)} {s : Native.Execute.State}
    (rep : ExecuteControl.Rep c s) (wins : Native.Execute.Windows e.program s)
    (inside : s.pc < s.limit) (size : e.program.length ≤ 4000000)
    (payload : State σ) {max budget : Nat} (good : Valid e payload max budget) (small : budget < 2^32)
    (dst : Option UInt8) :
    Option.Rel (Same e max budget) (layoutBody e c payload dst)
      ((Native.selectAt e.program s.ordinals s.pc (view e payload)).bind (Save dst)) := by
  unfold layoutBody Native.selectAt
  rw [program_units e.abi _ size, LayoutPass.query_execution _ _ rep wins inside size]
  simp only [bind,Option.bind_assoc]
  apply PolicyExec.relBind (BaseValue.pay_eq e payload _ good small)
  intro next vm paid
  rw [← paid.2.2]
  cases out : Layout.runWord e.program s.pc (fun i => (s.ordinals.map Nat.toUInt8).reverse[i]?.getD 0) with
  | none => exact .none
  | some counters =>
    by_cases representable : counters.selected.toNat < 4294967295
    · have narrow : counters.selected.toUInt32.toNat = counters.selected.toNat := by
        rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
      simpa [guard, imported, representable, narrow] using finish_eq e next paid.2.1 dst counters.selected.toUInt32
    · simp [guard, imported, representable, failure]


private def destination : Bytes → Option UInt8
  | [0x1b,0xfe,d] => some d
  | _ => none

private def allowed : Option UInt8 → Bool
  | none => true
  | some d => d.toNat < 15

private theorem readForm_eq (e : Env σ) (r : Reader) {max : Nat} (live : r.Live e.program max)
    {h : UInt8} {args rest : Bytes} (form : LayoutForm h args) (input : r.unread e.program = args ++ rest) :
    readForm e r = if allowed (destination args) then some (destination args, r.skip args.length) else none := by
  cases form with
  | here =>
    obtain ⟨kind, live', suffix⟩ := BaseValue.advance live input
    obtain ⟨sel, _, _⟩ := BaseValue.advance live' suffix
    simp only [readForm, kind, sel, bind, Option.bind_some]
    rfl
  | save d =>
    obtain ⟨kind, live', suffix⟩ := BaseValue.advance live input
    obtain ⟨sel, live'', tail⟩ := BaseValue.advance live' suffix
    obtain ⟨dst, _, _⟩ := BaseValue.advance live'' tail
    simp only [readForm, kind, sel, dst, bind, Option.bind_some]
    by_cases fits : d.toNat < 15
    · simp [guard, allowed, destination, fits]; rfl
    · simp [guard, allowed, destination, fits, failure]

private def native (e : Env σ) (s : Native.Execute.State) (m : Machine) (args : Bytes) := do
  let paid ← m.debit 1
  let d := destination args
  guard (allowed d)
  let chosen ← Native.selectAt e.program s.ordinals s.pc paid
  let after ← Save d chosen
  return (Sum.inr ({s with pc := s.pc + 1 + args.length},after) :
    Sum Machine (Native.Execute.State × Machine))

private theorem native_eq (e : Env σ) (s : Native.Execute.State) (m : Machine) {h args rest}
    (form : LayoutForm h args) (inside : s.pc ≠ s.limit)
    (input : rangeBytes e.program s.pc s.limit = h :: (args ++ rest)) :
    Native.Execute.executionStep e.ctx e.program (s,m) = native e s m args := by
  unfold Native.Execute.executionStep
  change (if s.pc = s.limit then _ else match rangeBytes e.program s.pc s.limit with
    | [] => none | _ :: _ => _) = _
  rw [if_neg inside,input]
  have parsed : Wire.frame h (args ++ rest) = some (.op args rest) := by
    cases form <;> rfl
  simp only [Wire.CHeader.fromAction_eq, parsed]
  cases form with
  | here =>
    unfold native
    cases m.debit 1 <;> rfl
  | save d =>
    unfold native
    cases m.debit 1 with
    | none => rfl
    | some paid =>
      by_cases fits : d.toNat < 15 <;>
        simp [Walker.stepWithSite, destination, allowed, Save, fits, guard, failure, Option.bind_assoc]

/-- One source header and the corresponding native execution step agree for
both HERE and SAVE, including the nested layout walk and all rejected exits. -/
theorem layoutHeader_eq (e : Env σ) {c : Step.State (State σ)} {s : Native.Execute.State}
    (rep : ExecuteControl.Rep c s) (wins : Native.Execute.Windows e.program s) {max budget : Nat}
    (good : Valid e c.payload max budget) (small : budget < 2^32)
    (live : (window c).Live e.program max) (size : e.program.length ≤ 4000000)
    {h : UInt8} {args rest : Bytes} (form : LayoutForm h args)
    (bytes : rangeBytes e.program s.pc s.limit = h :: (args ++ rest)) :
    Option.Rel (fun c out => ∃ t, out = Sum.inr t ∧ Related e max budget c t)
      (layoutHeader e c) (Native.Execute.executionStep e.ctx e.program (s,view e c.payload)) := by
  have actual : (window c).unread e.program = h :: (args ++ rest) := by
    simpa [Reader.unread,window,rangeBytes,rep.fields.1,rep.fields.2.1] using bytes
  have length := Reader.unread_length live
  rw [actual] at length
  simp only [List.length_cons, List.length_append,window] at length
  have inside : s.pc < s.limit := by rw [rep.fields.1,rep.fields.2.1]; omega
  rw [native_eq e s _ form (Nat.ne_of_lt inside) bytes]
  obtain ⟨read,live',suffix⟩ := BaseValue.advance live actual
  have op : h = 0xb0 := by cases form <;> rfl
  let r := (window c).skip 1
  let endHeader := r.skip args.length
  have destinationRead := readForm_eq e r live' form suffix
  have rLive : endHeader.Live e.program max := Reader.skip_live live' (by
    rw [← Reader.unread_length live',suffix,List.length_append]; omega)
  have valid : Valid e {c.payload with code := r} max budget := ⟨live',good.2⟩
  simp only [layoutHeader,read,op,guard,if_true,bind,Option.bind_some,pure,native]
  change Option.Rel _ ((BaseValue.pay {c.payload with code := r} 1).bind _) (((view e c.payload).debit 1).bind _)
  apply PolicyExec.relBind (BaseValue.pay_eq e {c.payload with code := r} 1 valid small)
  intro paid vm post
  rw [post.1,destinationRead]
  by_cases fits : allowed (destination args) = true
  · simp only [fits,if_true,Option.bind_some]
    have advanced : Valid e {paid with code := endHeader} max budget := ⟨rLive,post.2.1.2⟩
    have eq := layoutBody_eq e rep wins inside size {paid with code := endHeader} advanced small (destination args)
    change Option.Rel _ _ ((Native.selectAt _ _ _ (view e paid)).bind _) at eq
    rw [post.2.2] at eq
    simp only [← Option.bind_assoc]
    apply PolicyExec.relBind eq
    intro out m post'
    change Option.Rel _ (some _) (some _)
    refine .some ⟨_,rfl,?_,post'.1,post'.2⟩
    have geom : endHeader.pos = s.pc + 1 + args.length := by simp [endHeader,r,Reader.skip,window,rep.fields.1]
    have cap : endHeader.pos < 2^64 := by have := rLive.backing; have := rLive.cursor; omega
    have p := rep.advance endHeader.pos.toUInt64 out
    have q : endHeader.pos.toUInt64.toNat = s.pc + 1 + args.length := (UInt64.toNat_ofNat_of_lt' cap).trans geom
    rw [q] at p
    exact p
  · simp [fits, failure]

end RegScript.CSource.SigSite
