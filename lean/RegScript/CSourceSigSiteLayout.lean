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

private def LayoutCode.lines (g : LayoutCode) : List String := [
  "    if (selector == SIGSITE_HERE || selector == SIGSITE_SAVE) {",
  "        uint8_t dst = 0;",
  "        _Bool save = selector == SIGSITE_SAVE;",
  "        if (save && (!rs_byte(r, &dst) || dst >= RS_REGISTERS))",
  "            return 0;",
  s!"        if (!debit(m, units(program.len, {g.width})))",
  "            return 0;",
  "        Layout layout = {.offset = offset, .ordinals = ordinals};",
  s!"        if (walk(m, program, 1, &layout) != COMPLETE || layout.result >= {g.sentinel}U)",
  "            return 0;",
  "        site = (uint32_t)layout.result;",
  "        if (save) {",
  "            uint8_t out[] = {(uint8_t)(site >> " ++ toString g.high ++ "), (uint8_t)(site >> " ++
    toString g.middle ++ "), (uint8_t)(site >> " ++ toString g.low ++ "), (uint8_t)site};",
  "            if (!rs_write_value(m, dst, (RsSpan){out, sizeof (out)}))",
  "                return 0;", "        }"]

private def imported : {g : LayoutCode // ((cFunctionLines! "signature_site").drop 5).take 16 = g.lines} :=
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

def layoutHeader (e : Env σ) (c : Step.State (State σ)) : Option (Step.State (State σ)) := do
  let (op,r) ← Reader.byte? e.program (window c)
  guard (op = 0xb0)
  let paid ← BaseValue.pay {c.payload with code := r} ScanHeader.dispatchCost
  let (kind,a) ← Reader.byte? e.program paid.code
  guard (kind.toNat = cEnumValue! "P_SIGSITE")
  let (sel,b) ← Reader.byte? e.program a
  let (dst,endHeader) ← if sel.toNat = cEnumValue! "SIGSITE_SAVE" then do
    let (d,endHeader) ← Reader.byte? e.program b
    guard (d.toNat < cEnumValue! "RS_REGISTERS")
    pure (some d,endHeader)
    else do guard (sel.toNat = cEnumValue! "SIGSITE_HERE"); pure (none,b)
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

end RegScript.CSource.SigSite
