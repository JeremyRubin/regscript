import RegScript.Nano.Symbolic.Digest
import RegScript.Nano.Symbolic.Literal

namespace RegScript.NanoBase.Symbolic.Digest
open Std.Tactic.BVDecide ShaMessage Frame

def supplied (ctx : VM.Context) (site : UInt32) (flag : UInt8) : Paths Bytes :=
  match read ctx site flag with
  | none => .reject
  | some bs => .done bs

theorem supplied_eq (env : BVExpr.Assignment) (ctx : VM.Context) (site : UInt32) (flag : UInt8) :
    (supplied ctx site flag).eval env = read ctx site flag := by
  unfold supplied
  cases read ctx site flag <;> rfl

def select (ctx : VM.Context) (site : UInt32) (x : ByteExpr) : List UInt8 → Paths Bytes
  | [] => .reject
  | f::fs => .split (equal [x] [literal f]) (supplied ctx site f) (select ctx site x fs)

theorem select_eq (env : BVExpr.Assignment) (ctx : VM.Context) (site : UInt32)
    (x : ByteExpr) (fs : List UInt8) :
    (select ctx site x fs).eval env =
      if fs.contains (byte env x) then read ctx site (byte env x) else none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have test : (equal [x] [literal f]).eval env = true ↔ byte env x = f := by
      rw [equal_eq, List.map_singleton, List.map_singleton, List.cons.injEq]
      exact and_iff_left rfl
    simp only [select, Paths.eval, test, supplied_eq, ih, List.contains_cons]
    by_cases same : byte env x = f
    · simp [same]
    · simp [same]

def resolve (ctx : VM.Context) (site : UInt32) (operand : UInt8) (s : State) : Paths Bytes :=
  let src := operand &&& 0xbf
  if h : 16 ≤ src.toNat ∧ src.toNat < 31 then
    match s.registers ⟨src.toNat - 16, by omega⟩ with
    | [x] => select ctx site x [0,1,2,3,0x81,0x82,0x83]
    | _ => .reject
  else supplied ctx site src

theorem resolve_eq (env : BVExpr.Assignment) (ctx : VM.Context) (site : UInt32)
    (operand : UInt8) (s : State) (t : ReleaseMachine.State)
    (regs : ∀ r, readValue env (s.registers r) = t.registers r) :
    (resolve ctx site operand s).eval env =
      (VM.hashType {registers := t.registers} operand).bind (read ctx site) := by
  simp only [resolve, VM.hashType]
  split
  · rw [← regs]
    match s.registers ⟨(operand &&& 0xbf).toNat - 16, by omega⟩ with
    | [] | _::_::_ => rfl
    | [x] =>
      rw [select_eq, VM.CCrypto.sighashSlot_valid]
      change (if decide (VM.CCrypto.sighashSlot (byte env x) < 7) then _ else _) =
        read ctx site (byte env x)
      split
      · rfl
      · rename_i invalid
        have bad : ¬ (VM.CCrypto.sighashSlot (byte env x)).toNat < 7 :=
          fun h => invalid (decide_eq_true (UInt8.lt_iff_toNat_lt.mpr h))
        simp only [read, guard, bad, ↓reduceIte]
        rfl
  · exact supplied_eq env ctx site _

def execute (ctx : VM.Context) (offset dst : Nat) : Handler :=
  nextByte fun operand => charge 25 <| lastStep fun s =>
    let site := (VM.codePosition offset operand).toUInt32
    resolve ctx site operand s >>= fun bs => write dst (bs.map literal) s

private theorem write_eq_cache (env : BVExpr.Assignment) (ctx : VM.Context)
    (args : Bytes) (s : State) (t : ReleaseMachine.State) (h : RepresentsCode env ctx args s t)
    (site : UInt32) (flag : UInt8) (dst : Nat) :
    Option.Rel (RepresentsCode env ctx args)
      ((read ctx site flag).bind fun bs => (write dst (bs.map literal) s).eval env)
      ((CSource.Sighash.cached (provider ctx) (t.cache.atSite site) flag).bind fun p =>
        (ReleaseMachine.write dst p.1.val {t with cache := p.2}).map Prod.snd) := by
  have ok := fetch ctx t.cache site flag h.cache
  generalize read ctx site flag = a at ok ⊢
  generalize CSource.Sighash.cached (provider ctx) (t.cache.atSite site) flag = b at ok ⊢
  cases ok with
  | none => exact .none
  | some rel =>
    rename_i bs pair
    have updated : RepresentsCode env ctx args s {t with cache := pair.2} :=
      {h with cache := rel.2}
    have result := write_eq dst (bs.map literal) updated
    rw [literal_eq, rel.1] at result
    rw [rel.1]
    exact result

theorem execute_eq (env : BVExpr.Assignment) (host : ReleaseMachine.Host)
    (os : List Nat) (offset dst : Nat) :
    Correct env host.context (execute host.context offset dst)
      (ReleaseMachine.sigHash false host os.head? offset dst) := by
  simp only [execute, ReleaseMachine.sigHash, CSource.ReleaseEffects.choose_eq,
    ReleaseMachine.effects, Bool.false_eq_true, ↓reduceIte]
  apply nextByte_eq
  intro operand
  apply charge_eq
  apply lastStep_eq
  intro args s t h
  rw [Paths.eval_bind, resolve_eq _ _ _ _ _ t h.registers, Option.bind_assoc]
  simp only [mapped, lifted]
  let site := (VM.codePosition offset operand).toUInt32
  change Option.Rel _ _ ((VM.hashType {registers := t.registers} operand).bind fun flag =>
    (CSource.Sighash.cached (provider host.context) (t.cache.atSite site) flag).bind fun p =>
      (ReleaseMachine.write dst p.1.val {t with cache := p.2}).map Prod.snd)
  cases VM.hashType {registers := t.registers} operand with
  | none => exact .none
  | some flag => exact write_eq_cache env host.context args s t h site flag dst

end RegScript.NanoBase.Symbolic.Digest
