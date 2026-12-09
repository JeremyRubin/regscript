import RegScript.CSourceCurves
import RegScript.CSourceCharge
import RegScript.CSourcePolicyRead

namespace RegScript.CSource.CurveLoad
open VM

/-- The load_curve start pointer precedes the width, so the native domain
callback receives the original descriptor slice from the program. -/
def raw (provider : Curves.Provider) (program : Bytes) (r : Reader) (w : Charge.Work) :
    Option (Reader × Charge.Work × Curves.CurveArg) := do
  let body := Curves.loading.val
  let (width, fieldsAt) ← r.byte? program
  if width = 0 then
    let (id, next) ← PolicyRead.compact? program fieldsAt
    guard (id ≤ body.maxId)
    return (next, w, ⟨id, if id = 0 then body.secpWidth else body.p521Width, []⟩)
  guard (width.toNat ≤ body.maxWidth)
  let (fields, next) ← PolicyRead.payload fieldsAt program (body.fields * width.toNat)
  guard (fields.head? != some 0)
  let desc := (program.drop ((r.data.map (· + r.pos)).getD 0)).take (1 + fields.length)
  let limbs := units width.toNat
  let (true, paid) ← Charge.debit (units desc.length + body.fieldFactor * limbs * limbs) w | none
  guard (provider.domain desc)
  return (next, paid, ⟨-1, width.toNat, desc⟩)

def cost (width : UInt8) := units (1 + 6 * width.toNat) + 4 * (units width.toNat)^2

inductive Encoding where
  | secp | p521
  | explicit (width : UInt8) (fields : Bytes) (nonzero : width ≠ 0) (length : fields.length = 6 * width.toNat)

def Encoding.bytes : Encoding → Bytes
  | .secp => [0,0]
  | .p521 => [0,1]
  | .explicit width fields _ _ => width :: fields

/-- Observe the domain tag and descriptor bytes installed in the C machine. -/
def installed (arg : Curves.CurveArg) : Domain :=
  if arg.id = 0 then .named 0 else if arg.id = 1 then .named 1
  else .explicit arg.width arg.descriptor.tail

theorem raw_explicit (provider : Curves.Provider) (program : Bytes) (r : Reader) (w : Charge.Work)
    {max : Nat} (live : r.Live program max) (width : UInt8) (fields tail : Bytes)
    (nz : width ≠ 0) (len : fields.length = 6*width.toNat)
    (wire : r.unread program = (width :: fields) ++ tail) :
    raw provider program r w = (do
      guard (width.toNat ≤ 66)
      guard (fields.head? != some 0)
      let (true, paid) ← Charge.debit (cost width) w | none
      guard (provider.domain (width :: fields))
      return ((r.skip 1).skip fields.length, paid, Curves.curveArg (.explicit width.toNat fields))) := by
  have total := Reader.unread_length live
  rw [wire] at total
  have room : 1 + fields.length ≤ r.len - r.pos := by simp at total; omega
  have nextLive := Reader.skip_live live (n := 1) (by omega)
  have nextWire : (r.skip 1).unread program = fields ++ tail := by rw [Reader.unread_skip, wire]; rfl
  have desc := Reader.borrowed_bytes (n := 1 + fields.length) live room
  rw [wire, show 1 + fields.length = (width :: fields).length by simp; omega, List.take_left] at desc
  have took := PolicyRead.payload_step nextLive (6*width.toNat)
  rw [nextWire, ← len] at took
  simp only [List.length_append, Nat.le_add_right, if_true, List.take_left] at took
  simp only [raw, PolicyRead.byte_step live, wire, List.cons_append, List.head?_cons, Option.map_some,
    bind, Option.bind_some, nz, ↓reduceIte, Curves.loading, ← len, took]
  simp only [List.length_cons, Nat.add_comm _ 1] at desc
  rw [desc]
  simp [cost, Curves.curveArg, Nat.pow_two, ← Nat.mul_assoc, len, Nat.add_comm]
  rfl

end RegScript.CSource.CurveLoad
