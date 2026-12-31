import Link.Transaction
import RegScript.Policy
import Link.Memory

/-! Service contracts describe the ABI and returned memory. The
  mathematical decisions belong to the embedding's host functions. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

/-- Entry points and opaque context supplied by the embedding. -/
structure Services where
  user : Nat
  context : VM.Context
  sighashPC : Nat
  digestPC : Nat
  chainPC : Option Nat
  domainPC : Nat
  schnorrPC : Nat
  domain : Nat → Bytes → Bool
  schnorr : VM.Domain → Bytes → Bytes → Bytes → Option Bool
  transactionPC : Nat
  txContext : Extensions.TxGet.Context

def Services.transaction (h : Services) : Transaction :=
  ⟨h.user, h.transactionPC, h.txContext⟩

/-- A null chain entry selects the linked digest loop. -/
def Services.chainTarget (h : Services) := (h.chainPC.map address).getD 0

/-- An explicit RsCurve points to a descriptor prefixed by its width. -/
structure Curve (domain : Nat → Prop) (m : RAM) (p : Nat) (d : VM.Domain) : Prop where
  mapped : Mapped domain 24 p
  room : p+24 ≤ 2^64
  width : readLE m 4 (p+4) = (VM.schnorrParams d).1
  fields : match d with
    | .named id => readLE m 4 p = id.val ∧ readLE m 8 (p+8) = 0 ∧ readLE m 8 (p+16) = 0
    | .explicit n xs =>
      1 ≤ n ∧ n ≤ 66 ∧ xs.length = 6*n ∧ readLE m 4 p = 4294967295 ∧
        readLE m 8 (p+16) = xs.length+1 ∧
        SourceOp.Borrow domain m (readLE m 8 (p+8)) (n.toUInt8::xs)

variable {domain : Nat → Prop} {m a : RAM} {p : Nat} {d : VM.Domain}

theorem Curve.bound (view : Curve domain m p d) : (VM.schnorrParams d).1 ≤ 66 := by
  cases d with
  | named id => simp only [VM.schnorrParams]; split <;> decide
  | explicit n xs => exact view.fields.2.1

theorem Curve.keep (view : Curve domain m p d)
    (same : ∀ i, p ≤ i → i < p+24 → a i = m i)
    (data : ∀ i, readLE m 8 (p+8) ≤ i → i < readLE m 8 (p+8)+readLE m 8 (p+16) →
      a i = m i) : Curve domain a p d := by
  have width : readLE a 4 (p+4) = readLE m 4 (p+4) :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  have id : readLE a 4 p = readLE m 4 p :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  have ptr : readLE a 8 (p+8) = readLE m 8 (p+8) :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  have len : readLE a 8 (p+16) = readLE m 8 (p+16) :=
    read_same _ _ (fun i lo hi => same i (by omega) (by omega))
  refine ⟨view.mapped,view.room,width.trans view.width,?_⟩
  cases d with
  | named i =>
    exact ⟨id.trans view.fields.1,ptr.trans view.fields.2.1,len.trans view.fields.2.2⟩
  | explicit n xs =>
    obtain ⟨pos,cap,size,tag,count,span⟩ := view.fields
    refine ⟨pos,cap,size,id.trans tag,len.trans count,?_⟩
    rw [ptr]
    apply span.keep
    rw [List.length_cons, ← count]
    exact data

/-- Only the output byte may change. Its value is unspecified on
    backend failure and equals the predicate on success. -/
def predicateRAM (m : RAM) (out : Nat) (reply : Option Bool) (a : RAM) : Prop :=
  (∀ i, i ≠ out → a i = m i) ∧ (∀ b, reply = some b → readLE a 1 out = b.toNat)

theorem predicateRAM.exists (m : RAM) (out : Nat) (reply : Option Bool) :
    ∃ a, predicateRAM m out reply a := by
  cases reply with
  | none => exact ⟨m,fun _ _ => rfl,fun _ h => by contradiction⟩
  | some b =>
    refine ⟨storeLE m 1 out b.toNat,fun i ne => store_outside _ _ _ _ _ (by omega),?_⟩
    rintro x h
    cases h
    exact read_store _ _ _ _ (by cases b <;> decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
