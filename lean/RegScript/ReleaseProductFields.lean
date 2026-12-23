import RegScript.Wire

namespace RegScript.ReleaseProduct

def handles (kind : UInt8) : Bool :=
  kind == 12 || (176 ≤ kind.toNat && kind.toNat ≤ 191)

/-- The width includes the kind. Only MULADD needs a separate
destination byte. Its range is checked during execution. -/
def width (kind : UInt8) : Nat := if kind = 12 then 6 else 3

end RegScript.ReleaseProduct
