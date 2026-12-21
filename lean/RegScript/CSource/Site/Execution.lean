import RegScript.CSource.Site.Fields
import RegScript.CSource.Site.Selection
import RegScript.CSourceCharge
import RegScript.CSourceReleaseEffects

namespace RegScript.CSource.SignatureSite
open VM ReleaseMachine

def price (p : Plan) (size : Nat) := Charge.sizeCode.eval size p.divisor

theorem price_eq (size : Nat) : price plan size = units size := by
  rw [price,divisor_eq,Charge.size_code,RestrictedC.units_eval]
  unfold units
  omega

/-- The addition inside units fits on either supported size_t, including
when the caller supplies the largest admissible main program. -/
theorem price_fits (abi : Charge.SizeABI) (size : Nat) (bound : size ≤ 4000000) :
    Charge.spanUnits abi size selected.divisor = price selected size := by
  rw [selected_eq,divisor_eq,price_eq,Charge.spanUnits_eq_bounded abi size bound]

def scalar (p : Plan) (bytes : Bytes) : Op Nat := do
  guard (!p.tooLong bytes.length)
  pure (bytes.foldl p.append 0).toNat

def finish (p : Plan) (write : Bytes → Op Unit) (save : Bool) (n : Nat) : Op Nat := do
  guard (!p.overflow n)
  let site := n.toUInt32
  if save then write (p.pack site)
  pure site.toNat

/-- The layout callback is forced only after a successful charge.
An invalid register stops before charging. A failed write stops before
the single call to the cache helper. -/
def execute (p : Plan) (ord : Option Nat) (size : Nat) (walk : Unit → Option Nat) : Op Unit := do
  let e := ReleaseEffects.words ord
  let sel ← e.codeByte
  let v ← if p.layout sel then do
    let save := p.save sel
    let dst ← if save then do
      let reg ← e.codeByte
      guard (!p.badRegister reg.toNat)
      pure reg.toNat
    else pure 0
    e.debit (price p size)
    let n ← liftM (walk ())
    finish p (e.write dst) save n
  else do
    let bytes ← e.source sel
    scalar p bytes
  changeCache fun cache => Sighash.select cache v.toUInt32

theorem scalar_run (bytes : Bytes) : scalar plan bytes = (do
    guard (bytes.length ≤ 4)
    pure (unsigned bytes)) := by
  unfold scalar
  rw [length_eq]
  by_cases fits : bytes.length ≤ 4
  · simp only [fits,decide_true,scalar_eq bytes fits]
  · simp [guard,fits,failure,bind]
    rfl

theorem finish_run (write : Bytes → Op Unit) (save : Bool) (n : Nat) : finish plan write save n = (do
    guard (n < 0xffffffff)
    if save then write (bigEndian n 4)
    pure n) := by
  unfold finish
  rw [representable]
  by_cases fits : n < 0xffffffff
  · have narrow : n.toUInt32.toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
    simp only [fits,decide_true,bytes_eq,narrow]
  · simp [guard,fits,failure,bind]
    rfl

end RegScript.CSource.SignatureSite
