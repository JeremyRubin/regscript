import RegScript.CSource.Policy.Installed

namespace RegScript.CSource.Physical
open VM Curves CurveLoad

/-- The machine stores the callback argument itself. Projecting to a
domain forgets the named width and the explicit descriptor's first byte.
The invariant makes both recoverable from the projection. -/
structure StoredCurve where
  arg : CurveArg
  canonical : curveArg (installed arg) = arg

namespace StoredCurve

def initial : StoredCurve := ⟨⟨1,66,[]⟩,rfl⟩

def named (id : Fin 2) : StoredCurve where
  arg := ⟨id.val, if id.val = 0 then loading.secpWidth else loading.p521Width, []⟩
  canonical := by
    rw [loading_eq]
    revert id
    decide +kernel

theorem named_domain (id : Fin 2) : installed (named id).arg = .named id := by
  revert id
  decide +kernel

def explicit (width : UInt8) (fields : Bytes) : StoredCurve :=
  ⟨⟨-1,width.toNat,width :: fields⟩,by simp [curveArg,installed]⟩

theorem explicit_domain (width : UInt8) (fields : Bytes) :
    installed (explicit width fields).arg = .explicit width.toNat fields := rfl

end StoredCurve

end RegScript.CSource.Physical
