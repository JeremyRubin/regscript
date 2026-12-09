import RegScript.CSourceFunding
import RegScript.NativeReceipt

namespace RegScript.CSource.Admission
open Host Native

private structure Fields where
  program : Nat
  control : Nat
  withAnnex : Nat
  annex : Nat
  annexTag : UInt8
  controlTag : UInt8
  maxDepth : Nat
  hashSize : Nat

private def Fields.lines (f : Fields) : List String := [
  "    RsSpan program = items[" ++ toString f.program ++ "], control = items[" ++ toString f.control ++ "], annex = {0};",
  "    if (count == " ++ toString f.withAnnex ++ ") {",
  "        annex = items[" ++ toString f.annex ++ "];",
  s!"        if (!annex.len || annex.data[0] != {f.annexTag.toNat})", "            return 0;", "    }",
  "    if (control.len > 1 + " ++ toString f.maxDepth ++ " * " ++ toString f.hashSize ++
    " || control.len % " ++ toString f.hashSize ++ " != 1 || control.data[0] != " ++
    toString f.controlTag.toNat ++ " || !v->authenticate(v->user, program, control, annex))",
  "        return 0;"]

private structure Source (lines : List String) where
  fields : Fields
  source_eq : (lines.drop 16).take fields.lines.length = fields.lines

private def imported : Source (cFunctionLines! "rs_verify") := ⟨⟨1, 2, 4, 3, 80, 233, 128, 32⟩, by decide +kernel⟩

/-- Ordered byte spans passed to authenticate. An absent annex is a null,
zero-length span and a present annex includes the 0x50 tag. -/
structure Args where
  program : Bytes
  control : Bytes
  annex : Bytes
  deriving DecidableEq

def Args.ofEnvelope (e : Envelope) : Args :=
  ⟨e.program, 0xe9 :: e.siblings, (e.payload.map (0x50 :: ·)).getD []⟩

private def arguments (items : List Bytes) : Option Args := do
  let f := imported.fields
  let p ← items[f.program]?
  let c ← items[f.control]?
  let a ← if items.length = f.withAnnex then do
      let a ← items[f.annex]?
      guard (a.head? = some f.annexTag)
      pure a
    else pure []
  guard (c.length ≤ 1 + f.maxDepth * f.hashSize ∧ c.length % f.hashSize = 1)
  guard (c.head? = some f.controlTag)
  pure ⟨p, c, a⟩

private def referenceArgs (items : List Bytes) : Option Args := do
  let e ← envelope items
  guard (e.siblings.length % 32 = 0 ∧ e.siblings.length ≤ 4096)
  pure (Args.ofEnvelope e)

private theorem path_ok (path : Bytes) :
    ((path.length ≤ 4096 ∧ (path.length + 1) % 32 = 1) ↔
     (path.length % 32 = 0 ∧ path.length ≤ 4096)) := by omega

private theorem arguments_eq (items : List Bytes) (count : items.length = 3 ∨ items.length = 4) :
    arguments items = referenceArgs items := by
  match items with
  | [s, p, [], a] | [s, p, []] => simp [arguments, referenceArgs, envelope, imported, guard, failure]
  | [s, p, c :: path] =>
    by_cases ct : c = 0xe9
    · subst c
      simp [arguments, referenceArgs, envelope, imported, List.length_cons, guard, path_ok, Args.ofEnvelope]
    · simp [arguments, referenceArgs, envelope, imported, guard, ct, failure]
  | [s, p, c :: path, []] =>
    simp [arguments, referenceArgs, envelope, imported, guard, failure]
  | [s, p, c :: path, a :: tail] =>
    by_cases ct : c = 0xe9 <;> by_cases atag : a = 0x50
    all_goals (try subst c); (try subst a)
    all_goals simp [arguments, referenceArgs, envelope, imported, guard, *, path_ok, Args.ofEnvelope, failure]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at count <;> omega

/-- Witness size and the actual host call at the public verifier boundary.
The callback returns its authenticated context, or none on refusal. -/
def prepareCall (bits : Nat) (dataPresent : Bytes → Bool) (auth : Args → Option α)
    (items : List Bytes) : Option (Nat × α) := do
  let n ← Funding.physical bits true true true true dataPresent items
  let args ← arguments items
  return (n, ← auth args)

private theorem envelope_count {items : List Bytes} {e : Envelope} (h : envelope items = some e) :
    items.length = 3 ∨ items.length = 4 := by
  obtain rfl := envelope_eq_some.mp h
  obtain ⟨s,p,path,_|ann⟩ := e <;> simp [Envelope.items, leafWitness]

/-- For an arbitrary witness, authentication sees exactly the reference
program, control and annex if and only if admission reaches the callback.
The returned size funds the subsequent C machine initialization. -/
theorem prepareCall_eq (bits : Nat) (abi : bits = 32 ∨ bits = 64)
    (auth : Args → Option VM.Context) (items : List Bytes) (dataPresent : Bytes → Bool)
    (live : ∀ b ∈ items, b.length ≠ 0 → dataPresent b = true) :
    prepareCall bits dataPresent auth items =
      (admitEnvelope (fun e => auth (Args.ofEnvelope e)) items).map (fun (_, ctx) => (witnessSize items, ctx)) := by
  unfold prepareCall
  rw [Funding.physical_eq bits abi items dataPresent live]
  by_cases count : items.length = 3 ∨ items.length = 4
  · rw [arguments_eq items count]
    unfold referenceArgs admitEnvelope
    by_cases funded : witnessSize items ≤ 4000000
    · simp only [funded, count, and_self, ↓reduceIte, guard, pure, bind, Option.bind_some]
      cases h : envelope items with
      | none => rfl
      | some e =>
        by_cases depth : e.siblings.length % 32 = 0 ∧ e.siblings.length ≤ 4096
        all_goals simp [depth, failure, Option.bind]
        cases auth (Args.ofEnvelope e) <;> rfl
    · simp [funded, guard, failure]
  · have bad : envelope items = none := by
      cases h : envelope items with
      | none => rfl
      | some e => exact False.elim (count (envelope_count h))
    simp [count, admitEnvelope, bad, guard, failure]

end RegScript.CSource.Admission
