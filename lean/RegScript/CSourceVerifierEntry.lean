import RegScript.CSourceReleasePublic

namespace RegScript.CSource.ReleasePublic
open PooledEntry

abbrev ReceiptBody := Input → Receipt → Option Receipt

def services (body : ReceiptBody) (auth : Auth) (finish : Bool) : Services :=
  ⟨auth,body,finish⟩

/-- Public entry only passes bounded decoded spans to its body. -/
abbrev BodyAgrees (body : ReceiptBody) (host : ReleaseMachine.Host) :=
  ∀ (e : Input) (entry : Receipt), e.decoded.length ≤ 4000000 →
    body e entry = (ReleaseInterpreter.run host e.decoded e.stream entry.remaining.toNat).map
      (ReleaseInterpreter.bodyReceipt entry)

theorem decoded_bounded {e : Input} {ticks : UInt32} (h : e.admissible ticks = true) :
    e.decoded.length ≤ 4000000 := by
  simp [Input.admissible] at h
  exact h.1.1.1.1.1.1.2

private theorem pooled_service {body : ReceiptBody} {host : ReleaseMachine.Host}
    (agree : BodyAgrees body host) (auth : Auth) (finish : Bool) (e : Input) (ticks : UInt32) :
    PooledEntry.pooled e ticks (services body auth finish) =
      PooledEntry.pooled e ticks (ReleaseInterpreter.bodyServices ReleaseInterpreter.run host auth finish) := by
  unfold PooledEntry.pooled PooledEntry.verifyInput
  by_cases hg : e.admissible ticks = true
  · simp only [services,ReleaseInterpreter.bodyServices,funext (fun r => agree e r (decoded_bounded hg))]
    rfl
  · simp [hg,guard,failure,bind]

def pooledEntry (body : ReceiptBody) (auth : Auth) (finish : Bool) (items : List Bytes)
    (transmitted : Nat) (balance : Option UInt32) : Observation :=
  match balance,unpack items (some transmitted) with
  | some ticks,some e => PooledEntry.pooled e ticks (services body auth finish)
  | _,_ => zero

theorem pooledEntry_eq {body : ReceiptBody} {host : ReleaseMachine.Host}
    (agree : BodyAgrees body host) (auth : Auth) (finish : Bool) (items : List Bytes)
    (transmitted : Nat) (balance : Option UInt32) :
    pooledEntry body auth finish items transmitted balance =
      pooled ReleaseInterpreter.run host auth finish items transmitted balance := by
  cases balance <;> cases h : unpack items (some transmitted) <;>
    simp [pooledEntry,pooled,h,pooled_service agree]

/-- Standalone verification on the declared-leaf branch of verify_input. -/
def standaloneEntry (body : ReceiptBody) (auth : Auth) (finish : Bool) (items : List Bytes) :
    Receipt × Bool :=
  match unpack items none with
  | none => ({},false)
  | some e =>
    if e.admissible 0 && auth e.decoded e.control e.annex then
      match rawBudget e with
      | none => ({},false)
      | some ticks =>
        let out := PooledEntry.pooled e ticks (services body (fun _ _ _ => true) finish)
        (out.result,out.ok)
    else ({},false)

theorem standaloneEntry_eq {body : ReceiptBody} {host : ReleaseMachine.Host}
    (agree : BodyAgrees body host) (auth : Auth) (finish : Bool) (items : List Bytes) :
    standaloneEntry body auth finish items =
      standalone budget ReleaseInterpreter.run host auth finish items := by
  cases he : unpack items none with
  | none => simp [standaloneEntry,standalone,he]
  | some e =>
    simp only [standaloneEntry,standalone,he,rawBudget_eq]
    cases budget e <;> simp [pooled_service agree]

end RegScript.CSource.ReleasePublic
