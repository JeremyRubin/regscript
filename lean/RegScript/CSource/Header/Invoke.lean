import RegScript.CSource.Batch.Decode
import RegScript.CSource.Header.Packed
import RegScript.CSource.Header.Completion
import RegScript.CSource.Header.CallPlan

namespace RegScript.CSource.HeaderInvoke
open RestrictedC.Verifier (Expr Stmt)
open HeaderCall
open Driver (Status)

set_option maxRecDepth 8192

structure Plan where
  first : Nat
  last : Nat
  restore : Nat
  outside : Nat → Nat → Bool
  depth : Nat → Nat → Nat
  loops : Nat → Nat → Nat
  result : Bool → Status

private def bounds : Expr → Option (Nat → Nat → Bool)
  | .op op "int" (.convert .integral "unsigned int" (.load (.var "id" "uint8_t")))
      (.load (.arrow "routine_count" "unsigned int" (.load (.var "d" "Deques *")))) =>
    match op with
    | ">=" => some fun i n => decide (i ≥ n)
    | ">" => some fun i n => decide (i > n)
    | _ => none
  | _ => none

/-- Standalone calls and batch records enter through one helper. Its
restore guard precedes the ID read. The shared state parameter preserves
both the caller's total depth and the number of loop frames. -/
def decodeWith (visit arm : Stmt) : Option Plan := do
  let shared ← HeaderBatch.decodeWith visit arm
  let .block [_,_,_,.declare [⟨"restore","_Bool",some (.convert .truth "_Bool"
        (.op "==" "int" (.load (.param "header" "unsigned int"))
          (.convert .integral "unsigned int" (.hex restore "int")))),none,false⟩],gate,
      .doLoop (.block [_,_,_,bound,_,_,_,_,_,.branch _ reply .absent,_]) _,_] := visit | none
  let .op "&&" "int" (.convert .integral "int" (.load (.var "restore" "_Bool")))
      (.group (.op "||" "int" (.convert .integral "int" flag)
        (.load (.arrow "call_count" "unsigned int" (.load (.var "d" "Deques *")))))) ←
    HeaderOutcome.reject gate | none
  guard (definition flag)
  let (test,result) ← HeaderOutcome.decision reply
  let .convert .integral "int" (.call "_Bool"
        (.convert .function "_Bool (*)(Machine *, WalkState *, const DequeRoutine *, _Bool)"
          (.fn "call_deque_routine" "_Bool (Machine *, WalkState *, const DequeRoutine *, _Bool)"))
        [m,s,.load (.var "def" "const DequeRoutine *"),.load (.var "batch" "_Bool")]) := test | none
  guard (machine m && state s)
  return ⟨shared.first, shared.last, restore, ← bounds (← HeaderOutcome.reject bound),
    fun depth _ => depth, fun _ loops => loops, result⟩

def decode := decodeWith RestrictedC.Verifier.Batch.batchRules.visit.body

theorem decoded : (decode PackedArms.arms.call).isSome = true := by rfl
def plan := (decode PackedArms.arms.call).get decoded

theorem recovered : decodeWith BatchDecode.program.visit.body PackedArms.arms.call = some plan := by
  rw [BatchDecode.program_eq]
  exact (Option.some_get decoded).symm

def Plan.direct (p : Plan) (h : UInt8) := h.toNat == p.first || h.toNat == p.restore

theorem direct_eq (h : UInt8) : plan.direct h = true ↔ h = 0x5c ∨ h = 0x5e := by
  have f : ∀ j : Fin 256, plan.direct j.val.toUInt8 = true ↔
      j.val.toUInt8 = 0x5c ∨ j.val.toUInt8 = 0x5e := by decide +kernel
  simpa using f ⟨h.toNat,h.toNat_lt⟩

def Plan.blocked (p : Plan) (h : UInt8) (isDef : Bool) : Bool :=
  h.toNat == p.restore && isDef

theorem blocked_eq (h : UInt8) (defn : Option Nat) :
    (!plan.blocked h defn.isSome) = (!(h == 0x5e) || defn.isNone) := by
  have f : ∀ j : Fin 256, (j.val.toUInt8.toNat == plan.restore) = (j.val.toUInt8 == 0x5e) := by
    decide +kernel
  have eq : (h.toNat == plan.restore) = (h == 0x5e) := by simpa using f ⟨h.toNat,h.toNat_lt⟩
  cases defn <;> simp [Plan.blocked,eq]

theorem outside_eq (i n : Nat) : plan.outside i n = true ↔ n ≤ i := by
  exact decide_eq_true_iff

def read (defn : Option Nat) (h : UInt8) (count : Nat)
    (readRecord : Option (ReleaseBatch.Call × α)) : Option (ReleaseBatch.Call × α) := do
  guard (!plan.blocked h defn.isSome)
  let (call,next) ← readRecord
  if plan.outside call.id count then none else return (call,next)

theorem read_eq (defn : Option Nat) (h : UInt8) (count : Nat)
    (readRecord : Option (ReleaseBatch.Call × α)) :
    read defn h count readRecord = (do
      guard (!(h == 0x5e) || defn.isNone)
      let (call,next) ← readRecord
      guard (call.id < count)
      return (call,next)) := by
  simp only [read,blocked_eq,bind]
  congr 1
  funext _
  cases readRecord with
  | none => rfl
  | some v =>
    obtain ⟨call,t⟩ := v
    by_cases valid : call.id < count <;> simp [outside_eq,valid,Nat.not_le.mpr,Nat.not_lt.mp,guard,failure]

theorem arguments_eq (depth loops : Nat) :
    (plan.depth depth loops,plan.loops depth loops) = (depth,loops) := by rfl

theorem result_eq (ok : Bool) : plan.result ok = if ok then .complete else .invalid := by rfl

/-- In execution mode a descriptor must exist before the call. The
service receives a bounded index into the admitted directory. Missing
descriptors give no execution, while a helper may return failure. -/
def Plan.finish (p : Plan) (count id depth loops : Nat)
    (call : Fin count → Nat → Nat → Option σ) : Option (Option σ) := do
  if valid : id < count then
    return HeaderCompletion.execute p.result
      (call ⟨id,valid⟩ (p.depth depth loops) (p.loops depth loops))
  else none

theorem finish_eq {count id : Nat} (valid : id < count) (depth loops : Nat)
    (call : Fin count → Nat → Nat → Option σ) :
    plan.finish count id depth loops call = some (call ⟨id,valid⟩ depth loops) := by
  have args := Prod.mk.inj (arguments_eq depth loops)
  simp only [Plan.finish,valid,↓reduceDIte,args.1,args.2,HeaderCompletion.execute_eq result_eq]
  rfl

end RegScript.CSource.HeaderInvoke
