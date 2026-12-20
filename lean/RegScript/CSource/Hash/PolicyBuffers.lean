import RegScript.CSource.Hash.PolicyValue

namespace RegScript.CSource.PolicyDigest
open RestrictedC.Verifier Clang Digest PolicyExec.Hash

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem program : Clang.read Hash.importedRsPolicyHash = Dispatch.lookup "rs_policy_hash" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 9) (by decide))

def read (p : Program) := PolicyHash.decode (p.tree false)

theorem imported : (Clang.read Hash.importedRsPolicyHash).bind read = some PolicyHash.rules := by
  cases ok : Clang.read Hash.importedRsPolicyHash with
  | none => rw [program] at ok; contradiction
  | some p =>
    rw [Option.bind_some,read,← Clang.sound ok]
    exact (Option.some_get PolicyHash.decoded).symm

def code : PolicyHashSpec := ((Dispatch.lookup "rs_policy_hash").bind read).get (by
  rw [← program,imported]; rfl)

theorem code_eq : code = PolicyHash.rules := by
  unfold code
  simp only [← program,imported,Option.get_some]

/-- The digest writes only the algorithm's output. A caller may
expose only initialized bytes, even when the array has more room. -/
def store (ctx : VM.Context) (alg : HashAlgorithm) (value buf : Bytes) : Option (Option Bytes) := do
  let some bs := Digest.call ctx alg [value] | return none
  guard (bs.length ≤ buf.length)
  return some (bs ++ buf.drop bs.length)

def span (ctx : VM.Context) (alg : HashAlgorithm) (value buf : Bytes) (width : Nat) :
    Option (Option Bytes) := do
  let some written ← store ctx alg value buf | return none
  guard (width ≤ alg.width ∧ width ≤ written.length)
  return some (written.take width)

theorem store_eq (ctx : VM.Context) (alg : HashAlgorithm) (value buf : Bytes)
    (space : buf.length = 32) :
    store ctx alg value buf =
      some ((Digest.call ctx alg [value]).map fun bs => bs ++ buf.drop alg.width) := by
  unfold store
  cases hit : Digest.call ctx alg [value] with
  | none => rfl
  | some bs =>
    obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    have fits : alg.width ≤ buf.length := by rw [space]; cases alg <;> decide
    simp [guard,out.property,fits]

theorem span_eq (ctx : VM.Context) (alg : HashAlgorithm) (value buf : Bytes) (width : Nat)
    (space : buf.length = 32) (exactWidth : width = alg.width) :
    span ctx alg value buf width = some (Digest.call ctx alg [value]) := by
  rw [span,store_eq _ _ _ _ space,exactWidth]
  cases hit : Digest.call ctx alg [value] with
  | none => rfl
  | some bs =>
    obtain ⟨out,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    simp [guard,List.take_left' out.property,out.property]

/-- The selected case determines whether value is replaced by a
span over inner. A failed inner digest skips the second call. -/
def run (ctx : VM.Context) (kind : UInt8) (value inner out : Bytes) :
    Option (Option Bytes) := do
  let some (_,first,last) := (PolicyHash.cases code).find? (fun c => c.1 == kind.toNat) | return none
  let n := if first == .sha256 then code.calls.1 else code.calls.2
  let some input ← if n == code.inner.1 then span ctx first value inner code.inner.2
    else some (some value) | return none
  let width := if last == .sha256 then code.output.1 else code.output.2
  span ctx last input out width

theorem rejected (ctx : VM.Context) (kind : UInt8) (value inner out : Bytes)
    (absent : PolicyHash.plan kind = none) : run ctx kind value inner out = some none := by
  unfold PolicyHash.plan at absent
  rw [run,code_eq]
  cases hit : (PolicyHash.cases PolicyHash.rules).find? (fun c => c.1 == kind.toNat) with
  | none => rfl
  | some c => rw [hit] at absent; contradiction

theorem run_eq (ctx : VM.Context) (k : Kind) (value inner out : Bytes)
    (space : inner.length = 32) (room : out.length = 32) :
    run ctx k.code value inner out =
      some (compute ctx k.first k.last (calls k.first == PolicyHash.rules.inner.1) value) := by
  obtain ⟨c,hit,eq⟩ := Option.map_eq_some_iff.mp (choose k)
  obtain ⟨tag,algs⟩ := c
  change algs = _ at eq
  subst algs
  rw [run,code_eq,hit]
  obtain ⟨innerWidth,outerWidth,_⟩ := spans k
  change (do
    let some input ← if calls k.first == PolicyHash.rules.inner.1 then
        span ctx k.first value inner PolicyHash.rules.inner.2 else some (some value) | return none
    span ctx k.last input out (resultSize k.last)) = _
  unfold compute
  by_cases two : calls k.first = PolicyHash.rules.inner.1
  · simp only [beq_iff_eq,two,↓reduceIte,span_eq _ _ _ _ _ space (innerWidth two)]
    cases Digest.call ctx k.first [value] with
    | none => rfl
    | some input => exact span_eq _ _ _ _ _ room outerWidth
  · simp only [beq_iff_eq,two,↓reduceIte]
    exact span_eq _ _ _ _ _ room outerWidth

def execute (ctx : VM.Context) (value : Bytes) :=
  (run ctx 0x0e value (List.replicate 32 0) (List.replicate 32 0)).join

theorem execute_eq (ctx : VM.Context) (value : Bytes) :
    execute ctx value = hash256 ctx value := by
  rw [execute,show (0x0e : UInt8) = Kind.hash256.code from rfl,
    run_eq _ _ _ _ _ List.length_replicate List.length_replicate,hash256,selected_eq]
  rfl

end RegScript.CSource.PolicyDigest
