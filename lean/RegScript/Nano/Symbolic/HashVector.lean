import RegScript.Nano.Symbolic.Segments
import RegScript.ReleaseOrdinary

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def hashN (width : Nat) (v : Value) := (digestExpr v).take width

theorem hashN_eq (sha : ctx.sha256 = Hash.sha256) (width : Nat) (v : Value) :
    VM.hashN ctx width (readValue env v) = some (readValue env (hashN width v)) := by
  simp only [VM.hashN, sha, Hash.sha256_length, beq_self_eq_true, guard, ↓reduceIte,
    hashN, readValue, List.map_take, digestExpr_eq]
  rfl

def counted (calls blocks : Nat) (k : Handler) : Handler := fun args s =>
  k args {s with hashCalls := bump s.hashCalls calls, hashBlocks := bump s.hashBlocks blocks}

theorem counted_eq (calls blocks : Nat) {k : Handler} {g : ReleaseMachine.Op Unit}
    (step : Correct env ctx k g) :
    Correct env ctx (counted calls blocks k) (ReleaseMachine.hashCount calls blocks >>= fun _ => g) := by
  intro args s t h
  exact step args {s with hashCalls := bump s.hashCalls calls, hashBlocks := bump s.hashBlocks blocks}
    {t with hashCalls := t.hashCalls + calls, hashBlocks := t.hashBlocks + blocks}
    {h with hashCalls := bump_eq calls h.hashCalls, hashBlocks := bump_eq blocks h.hashBlocks}

def hashFields (k : Nat × Nat → Handler) : Handler :=
  nextByte fun field =>
    let width := (field.toNat &&& 31) + 1
    let count := field.toNat >>> 5
    if count ≠ 0 then k (width,count)
    else nextByte fun n => ensure (n.toNat = 0 ∨ n.toNat > 7) (k (width,n.toNat))

theorem hashFields_eq {k : Nat × Nat → Handler} {g : Nat × Nat → ReleaseMachine.Op Unit}
    (step : ∀ pair, Correct env ctx (k pair) (g pair)) :
    Correct env ctx (hashFields k) (ReleaseHashFields.read ReleaseMachine.codeByte >>= g) := by
  simp only [hashFields, ReleaseHashFields.read, bind_assoc]
  apply nextByte_eq
  intro field
  split
  · exact step _
  · simp only [bind_assoc, pure_bind]
    exact nextByte_eq fun n => ensure_eq _ fun _ => step _

def hashVector (os : List Nat) (dst : Nat) : Handler :=
  hashFields fun (width,count) => segmentList os count fun parts =>
    let v := parts.flatten
    ensure (v.length ≤ 1024) <|
      charge (VM.blocks v.length + VM.units parts.length)
        (counted 1 (VM.blocks v.length) (lastStep (write dst (hashN width v))))

theorem hashVector_eq (host : ReleaseMachine.Host) (os : List Nat) (dst : Nat)
    (sha : host.context.sha256 = Hash.sha256) :
    Correct env host.context (hashVector os dst)
      (ReleaseMachine.hashVector false host os.head? dst) := by
  simp only [hashVector, ReleaseMachine.hashVector, CSource.ReleaseEffects.choose_eq,
    CSource.ReleaseEffects.segmentList_eq, ReleaseMachine.effects, Bool.false_eq_true, ↓reduceIte]
  refine hashFields_eq fun pair => segmentList_eq os pair.2 fun parts => ?_
  have flat : (parts.map (readValue env)).flatten = readValue env parts.flatten := by
    simp only [readValue, List.map_flatten]; rfl
  rw [flat, hashN_eq sha, show (readValue env parts.flatten).length = parts.flatten.length
    from List.length_map _, List.length_map]
  refine ensure_eq _ fun _ => charge_eq _ ?_
  exact counted_eq _ _ (writeLast_eq dst _)

end RegScript.NanoBase.Symbolic.Frame
