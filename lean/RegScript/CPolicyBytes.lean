import RegScript.Execute

namespace RegScript.VM.CPolicyBytes

inductive Kind where
  | xor | and | or | invert | reverse
  deriving DecidableEq

def Kind.code : Kind → UInt8
  | .xor => 0x25 | .and => 0x26 | .or => 0x27 | .invert => 0x28 | .reverse => 0x29

def Kind.binary : Kind → Bool
  | .xor | .and | .or => true
  | _ => false

@[export regscript_policy_byte_at]
def byteAt (op a b : UInt8) : UInt8 :=
  match op with
  | 0x25 => a ^^^ b
  | 0x26 => a &&& b
  | 0x27 => a ||| b
  | 0x28 => a ^^^ 255
  | _ => a

def Kind.output (kind : Kind) (x y : Bytes) : Bytes :=
  match kind with
  | .xor => paddedZip (· ^^^ ·) x y
  | .and => paddedZip (· &&& ·) x y
  | .or => paddedZip (· ||| ·) x y
  | .invert => x.map (· ^^^ 255)
  | .reverse => x.reverse

private theorem zip_length (f : UInt8 → UInt8 → UInt8) (x y : Bytes) :
    (paddedZip f x y).length = max x.length y.length := by
  induction x generalizing y with
  | nil => simp [paddedZip]
  | cons a x ih =>
    cases y <;> simp [paddedZip, ih]

private theorem zip_byte (f : UInt8 → UInt8 → UInt8) (x y : Bytes) (i : Nat)
    (hi : i < max x.length y.length) :
    (paddedZip f x y)[i]? = some (f (x[i]?.getD 0) (y[i]?.getD 0)) := by
  induction x generalizing y i with
  | nil =>
    have h : i < y.length := by simpa using hi
    simp [paddedZip, List.getElem?_eq_getElem h]
  | cons a x ih =>
    cases y with
    | nil =>
      have h : i < (a :: x).length := by simpa using hi
      change ((a :: x).map (fun t => f t 0))[i]? = _
      rw [List.getElem?_map, List.getElem?_eq_getElem h]
      simp
    | cons b y =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [paddedZip, List.getElem?_cons_succ]
        apply ih
        simpa using hi

theorem output_length (kind : Kind) (x y : Bytes) :
    (kind.output x y).length = (if kind.binary then max x.length y.length else x.length) := by
  cases kind <;> simp [Kind.output, Kind.binary, zip_length]

/-- The C checker observes an arbitrary output byte. For BYTEREV the source
index counts from the end. All binary operations extend shorter inputs with zero. -/
theorem output_byte (kind : Kind) (x y : Bytes) (i : Nat) (hi : i < (kind.output x y).length) :
    (kind.output x y)[i]? = some (byteAt kind.code
      (x[if kind = .reverse then x.length-1-i else i]?.getD 0) (y[i]?.getD 0)) := by
  cases kind with
  | xor | and | or =>
    simp only [Kind.output, zip_length] at hi
    simpa [Kind.output, Kind.code, byteAt] using zip_byte _ x y i hi
  | invert =>
    have h : i < x.length := by simpa [Kind.output] using hi
    simp [Kind.output, Kind.code, byteAt, List.getElem?_eq_getElem h]
  | reverse =>
    have h : i < x.length := by simpa [Kind.output] using hi
    have h' : x.length-1-i < x.length := by omega
    simp [Kind.output, Kind.code, byteAt, List.getElem?_reverse h, List.getElem?_eq_getElem h']

def args (kind : Kind) (a b : UInt8) : Bytes :=
  if kind.binary then [kind.code, a, b] else [kind.code, a]

/-- Exact operand lookup, additional work and destination write at the policy
handler boundary. The common dispatch charge is paid by the caller. -/
theorem policy_eq (kind : Kind) (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (a b : UInt8) (st : Machine) :
    policy ctx frame offset dst (args kind a b) st = (do
      let x ← st.source frame.ordinals.head? a
      let y ← if kind.binary then st.source frame.ordinals.head? b else some []
      let paid ← st.debit (units (x.length + y.length))
      paid.write dst (kind.output x y)) := by
  cases kind <;> simp [args, Kind.code, Kind.binary, Kind.output, policy]

end RegScript.VM.CPolicyBytes
