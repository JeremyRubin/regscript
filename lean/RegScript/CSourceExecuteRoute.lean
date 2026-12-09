import RegScript.CSourceSigSiteLayout
import RegScript.CSourceMixedWalk

namespace RegScript.CSource.ExecuteRoute
open Wire MixedExec

inductive Tag where | ordinary | layout | control | marker | policyMarker | invalid
  deriving DecidableEq

/-- A checked operand read reports INVALID at the end of the reader and
leaves an unbacked access visible as a fault. -/
private def checked (program : Bytes) (r : Reader) (next : UInt8 → Reader → Option Tag) :
    Option Tag := do
  let (ok, r, b) ← Reader.load program r 0
  if ok then next b r else return .invalid

private theorem checked_some {program : Bytes} {r out : Reader} {b : UInt8}
    (read : Reader.byte? program r = some (b,out)) (next : UInt8 → Reader → Option Tag) :
    checked program r next = next b out := by
  unfold Reader.byte? at read
  cases got : Reader.load program r 0 with
  | none => simp [got] at read
  | some result =>
    obtain ⟨ok,r',b'⟩ := result
    cases ok <;> simp [got] at read
    obtain ⟨rfl,rfl⟩ := read
    simp [checked,got]

private def policy (program : Bytes) (r : Reader) (dst : Nat) : Option Tag :=
  checked program r fun kind code => do
    if dst != 0 && requiresZero kind then return .policyMarker
    if kind.toNat = ifKind then return .control
    if kind.toNat = cEnumValue! "P_SIGSITE" then
      return ← checked program code fun sel _ =>
        if sel.toNat = cEnumValue! "SIGSITE_HERE" ∨ sel.toNat = cEnumValue! "SIGSITE_SAVE" then
          some .layout else some .ordinary
    return .ordinary

/-- Classify a physical execution header using the projections of walk_header.
Only policy needs its kind byte, and only SIGSITE needs the selector. -/
def tag (program : Bytes) (r : Reader) : Option Tag := do
  let (h, code) ← Reader.byte? program r
  match ScanHeader.policyDest? h with
  | some dst => policy program code dst
  | none =>
    if ScanHeader.isBase h then return .ordinary
    let (op, dst) := ScanHeader.baseArgs h
    if op = cEnumValue! "OP_REPEAT" ∧ dst = 0 then return .control
    return .marker

private theorem base_tag {program : Bytes} {r : Reader} {h : UInt8} {args rest : Bytes} {max : Nat}
    (live : r.Live program max) (wire : r.unread program = h :: args ++ rest)
    (f : h.toNat / 16 ∈ [0,1,3,4,6,7,9,10,12,13,14]) (ok : h ≠ 0xcf) :
    tag program r = some .ordinary := by
  have rule := base_route h f ok
  simp [tag, (BaseValue.advance live wire).1, rule.1, rule.2.1]

private theorem sig {program : Bytes} {r : Reader} {sel : UInt8} {tail : Bytes} {max : Nat}
    (live : r.Live program max) (wire : r.unread program = 0xb0 :: 0x1b :: sel :: tail) :
    tag program r = some (if sel = 0xff ∨ sel = 0xfe then .layout else .ordinary) := by
  obtain ⟨h,l₁,t₁⟩ := BaseValue.advance live wire
  obtain ⟨k,l₂,t₂⟩ := BaseValue.advance l₁ t₁
  obtain ⟨s,_,_⟩ := BaseValue.advance l₂ t₂
  have pred (n : UInt8) : sel.toNat = n.toNat ↔ sel = n := UInt8.toNat_inj
  unfold tag policy
  simp only [h, bind, Option.bind_some, show ScanHeader.policyDest? 176 = some 0 from rfl, checked_some k, checked_some s]
  change (if sel.toNat = (255 : UInt8).toNat ∨ sel.toNat = (254 : UInt8).toNat then some _ else some _) = _
  simp only [pred]; split <;> rfl

theorem layout_tag {program : Bytes} {r : Reader} {h : UInt8} {args rest : Bytes} {max : Nat}
    (live : r.Live program max) (wire : r.unread program = h :: args ++ rest)
    (form : SigSite.LayoutForm h args) : tag program r = some .layout := by
  cases form <;> exact sig live wire

theorem ordinary_tag {program : Bytes} {r : Reader} {h : UInt8} {args rest : Bytes} {max : Nat}
    (live : r.Live program max) (wire : r.unread program = h :: args ++ rest)
    (supported : Supported h args) : tag program r = some .ordinary := by
  cases supported
  case byte n family =>
    rcases family with f|f <;> apply base_tag live wire (by simp [f]) <;> intro eq <;> subst h <;> contradiction
  case sigSite sel hEq direct save =>
    subst h
    simpa [direct,save] using sig live wire
  case policy kind args family op =>
    obtain ⟨byte, live', rest⟩ := BaseValue.advance live wire
    have k := (BaseValue.advance live' rest).1
    have noMarker : ¬(h.toNat % 16 ≠ 0 ∧ requiresZero kind = true) := op.ordinary.1
    have noIf : kind.toNat ≠ ifKind := op.ordinary.2.1
    have noSite : kind.toNat ≠ cEnumValue! "P_SIGSITE" := op.ordinary.2.2
    simp [tag, byte, ScanHeader.policyDest_eq h family, policy, checked_some k, noMarker, noIf, noSite]
  all_goals
    apply base_tag live wire
    · simp_all
    · first | assumption | (intro eq; subst h; contradiction)

/-- An ordinary fixed or vector frame cannot be mistaken for a control entry. -/
private def isControl : Frame → Bool
  | .loop .. | .branch .. => true
  | _ => false

private theorem fixed_not_control (n : Nat) (xs : Bytes) (fr : Frame) (f : fixed n xs = some fr) :
    isControl fr = false := by
  simp only [fixed, bind, Option.bind_eq_some_iff, Prod.exists] at f
  obtain ⟨_, _, _, eq⟩ := f
  cases eq; rfl

private theorem policy_shape {kind : UInt8} {args : Bytes} {fr : Frame}
    (got : CPolicyFrame.framed (CPolicyFrame.format kind).toNat kind args = some fr)
    (control : isControl fr = true) : kind = 20 := by
  by_cases yes : (CPolicyFrame.format kind).toNat = 5
  · have table : ∀ i : Fin 256, (CPolicyFrame.format i.val.toUInt8).toNat = 5 →
        i.val.toUInt8 = 20 := by decide +kernel
    simpa using table ⟨_,kind.toNat_lt⟩ (by simpa using yes)
  · simp only [CPolicyFrame.framed] at got
    split at got
    all_goals first | (rename_i n; exact (yes n).elim) | skip
    all_goals try (solve | have := fixed_not_control _ _ _ got; contradiction | cases got; contradiction)
    all_goals
      repeat first
        | (split at got)
        | (simp only [bind, Option.bind_eq_some_iff, Prod.exists] at got; obtain ⟨_, _, _, got⟩ := got)
        | (exact (Bool.noConfusion (control.symm.trans (fixed_not_control _ _ _ got))))
        | (cases got; contradiction)
        | contradiction

private theorem control_prefix {h : UInt8} {wire : Bytes} {fr : Frame} (found : frame h wire = some fr)
    (control : isControl fr = true) : h = 0x50 ∨ ∃ rest, h = 0xb0 ∧ wire = 0x14 :: rest := by
  rw [← decodeFrame_eq] at found
  unfold decodeFrame at found
  split at found
  · cases found; contradiction
  split at found
  all_goals try (exact False.elim (Bool.noConfusion (control.symm.trans (fixed_not_control _ _ _ found))))
  all_goals try (solve | cases found; contradiction | contradiction)
  · by_cases valid : h = 0x50
    · exact .inl valid
    · simp [valid] at found; cases found; contradiction
  · cases wire with
    | nil => contradiction
    | cons k rest =>
      dsimp only at found
      split at found
      · cases found; contradiction
      · rename_i dest
        have eq := policy_shape found control
        subst k
        have hdr : h = 0xb0 := by
          by_cases e : h = 0xb0
          · exact e
          · simp [e, show CPolicyFrame.requiresZero 20 = true from rfl] at dest
        exact .inr ⟨rest,hdr,rfl⟩

theorem control_tag {program : Bytes} {r : Reader} {h : UInt8} {tail : Bytes} {max : Nat}
    (live : r.Live program max) (wire : r.unread program = h :: tail) {fr : Frame}
    (found : frame h tail = some fr) (control : match fr with | .loop .. | .branch .. => True | _ => False) :
    tag program r = some .control := by
  have yes : isControl fr = true := by cases fr <;> first | rfl | contradiction
  obtain eq | ⟨rest,eq,rfl⟩ := control_prefix found yes
  · subst h
    rw [tag, (BaseValue.advance live wire).1]; rfl
  · subst h
    obtain ⟨h,l,t⟩ := BaseValue.advance live wire
    simp only [tag, h, bind, Option.bind_some, show ScanHeader.policyDest? 176 = some 0 from rfl,
      policy, checked_some (BaseValue.advance l t).1]
    rfl

end RegScript.CSource.ExecuteRoute
