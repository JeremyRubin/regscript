import RegScript.Nano.Symbolic.PathRounds
import RegScript.Nano.Symbolic.Chain
import RegScript.Nano.Symbolic.Join
import RegScript.Nano.Symbolic.Load

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def leafHash (pre : Value) (width size : Nat) (index : BVExpr 64) (node : Value) :=
  hashN size (pre ++ (VM.bigEndian 0 width).map literal ++ encode width index ++ node)

theorem leafHash_eq (sha : ctx.sha256 = Hash.sha256) (pre : Value) (width size : Nat)
    (index : BVExpr 64) (node : Value) :
    VM.hashN ctx size [readValue env pre, VM.bigEndian 0 width,
      VM.bigEndian (index.eval env).toNat width, readValue env node].flatten =
      some (readValue env (leafHash pre width size index node)) := by
  rw [leafHash, ← hashN_eq sha]
  simp only [readValue, List.map_append, encode_eq, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rw [show ((VM.bigEndian 0 width).map literal).map (byte env) = _ from
    literal_eq env (VM.bigEndian 0 width)]

theorem pathDigest_eq (sha : ctx.sha256 = Hash.sha256) (pre : Value) (width size : Nat)
    (index : BVExpr 64) (depth : Nat) (node siblings : Value)
    (lo : 1 ≤ width) (hi : width ≤ 8) (small : size ≤ 520)
    (fit : (index.eval env).toNat < 256^width) (bound : depth ≤ 127)
    (len : siblings.length = depth*size) :
    CSource.ReleaseHashRounds.path false ctx (readValue env pre) width size
      (index.eval env).toNat depth (readValue env node) (readValue env siblings) =
      some (readValue env (pathRounds pre width size 0 index depth node siblings)) := by
  have count : (readValue env siblings).length = depth*size := (List.length_map _).trans len
  simp only [CSource.ReleaseHashRounds.path, guard, lo, hi, small, fit, bound, count, and_self,
    ↓reduceIte, Bool.false_eq_true, pure_bind, BaseMode.path_eq]
  exact pathRounds_eq sha env pre width size 0 index depth node siblings small len

def nodeSource (os : List Nat) (sel : UInt8) (size : Nat) (k : Value → Handler) : Handler :=
  if sel = 255 then stream size k else selected os sel k

theorem nodeSource_eq (os : List Nat) (sel : UInt8) (size : Nat)
    {k : Value → Handler} {g : Bytes → ReleaseMachine.Op Unit}
    (step : ∀ v, Correct env ctx (k v) (g (readValue env v))) :
    Correct env ctx (nodeSource os sel size k)
      (do
        let node ← if sel = 255 then ReleaseMachine.takeStream size
          else ReleaseMachine.source os.head? sel
        g node) := by
  unfold nodeSource
  split
  · exact stream_eq _ step
  · exact selected_eq os sel step

def path (os : List Nat) (dst : Nat) : Handler :=
  operand os fun pre => operand os fun raw =>
  ensure (raw.length ≤ 8) <|
  nextByte fun mode => nextByte fun packed => nextByte fun sel =>
    let index := number raw
    let width := 1 + packed.toNat/32
    let size := 1 + packed.toNat%32
    let depth := mode.toNat%128
    let leaf := mode.toNat/128
    choose (Join.fits (8*width) index) (nodeSource os sel size fun node =>
      ensure (node.length = size) <|
      stream (depth*size) fun siblings =>
        let parent := pre.length + 2*width + 2*size
        ensure (parent ≤ 1024) <|
        charge (Compute.path parent depth leaf) <|
        counted (depth + leaf) (depth * VM.blocks parent + leaf * VM.blocks (parent-size)) <|
        lastStep fun s =>
          let v := if leaf = 0 then node else leafHash pre width size index node
          write dst (pathRounds pre width size 0 index depth v siblings) s)
      (fun _ _ => .reject)

private theorem gate_eq (p : Predicate) {test : Prop} [Decidable test]
    {k : Handler} {op : ReleaseMachine.Op Unit}
    (test_eq : p.eval env = true ↔ test) (step : test → Correct env ctx k op) :
    Correct env ctx (choose p k (fun _ _ => .reject)) (guard test >>= fun _ => op) := by
  apply choose_eq _ test_eq
  · intro hit
    simp only [guard, hit, ↓reduceIte, pure_bind]
    exact step hit
  · intro miss args s t _
    simp only [guard, miss, ↓reduceIte]
    exact .none

theorem path_eq (host : ReleaseMachine.Host) (os : List Nat) (dst : Nat)
    (sha : host.context.sha256 = Hash.sha256) :
    Correct env host.context (path os dst)
      (ReleaseMachine.path false Compute.path host os.head? dst) := by
  simp only [path, ReleaseMachine.path, ReleaseMachine.withIndex, ReleaseMachine.readValue,
    CSource.ReleaseEffects.operand_eq, CSource.ReleaseEffects.choose_eq,
    ReleaseMachine.effects, Bool.false_eq_true, ↓reduceIte]
  refine operand_eq os fun pre => operand_eq os fun raw => ?_
  have len (v : Value) : (readValue env v).length = v.length := List.length_map _
  rw [len raw]
  refine ensure_eq _ fun short => nextByte_eq fun mode =>
    nextByte_eq fun packed => nextByte_eq fun sel => ?_
  rw [← index_eq env raw short]
  let width := 1 + packed.toNat/32
  let size := 1 + packed.toNat%32
  have test : (Join.fits (8*width) (number raw)).eval env = true ↔
      ((number raw).eval env).toNat < 256^width := by
    rw [Join.fits_eq, Nat.pow_mul]
  refine gate_eq _ test fun fit => ?_
  apply nodeSource_eq
  intro node
  rw [len node]
  refine ensure_eq _ fun _ => streamSized_eq _ fun siblings count => ?_
  rw [len pre]
  refine ensure_eq _ fun _ => charge_eq _ ?_
  have byteBound := packed.toNat_lt
  have digest := fun v => pathDigest_eq sha pre width size (number raw)
    (mode.toNat%128) v siblings (by unfold width; omega) (by unfold width; omega)
    (by unfold size; omega) fit (by omega) count
  unfold width size at digest
  split
  · rw [pure_bind, digest]
    exact counted_eq _ _ (writeLast_eq dst _)
  · rw [leafHash_eq sha]
    simp only [show ∀ bs : Bytes, (liftM (some bs) : ReleaseMachine.Op Bytes) = pure bs from
      fun _ => rfl, pure_bind, digest]
    exact counted_eq _ _ (writeLast_eq dst _)

end RegScript.NanoBase.Symbolic.Frame
