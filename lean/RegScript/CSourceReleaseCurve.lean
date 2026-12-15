import RegScript.ReleasePolicy

namespace RegScript.CSource.Curves
open VM ReleaseMachine

/-- The C descriptor length is one plus the exact size just consumed by
rs_take. The byte width is kept separately from the six encoded fields. -/
def loadDeclared (host : Host) : Op Unit := do
  let cfg := loading.val
  let w := (← ReleaseReaders.codeByte).toNat
  if w = 0 then
    let id := (← ReleaseReaders.compactCode).toNat
    if h : id < cfg.maxId + 1 then setCurve (.named ⟨id,h⟩) else failure
  else
    guard (w ≤ cfg.maxWidth)
    let n := cfg.fields*w
    let fields ← ReleaseReaders.takeCode n
    guard (fields.head? != some 0)
    let limbs := units w
    debit (units (1+n) + cfg.fieldFactor*limbs*limbs)
    guard (host.domain w fields)
    setCurve (.explicit w fields)

theorem loadDeclared_eq (host : Host) : loadDeclared host = ReleaseMachine.curve true host := by
  simp only [loadDeclared,ReleaseMachine.curve,loading,ReleaseEffects.choose_eq,ReleaseMachine.effects,
    ReleaseEffects.compactCode_eq,ReleaseEffects.takeCode_eq,ReleaseReaders.codeByte_eq,
    ReleaseReaders.compactCode_eq,ReleaseReaders.takeCode_eq,Nat.pow_two,Nat.mul_assoc,Nat.reduceAdd]
  rfl

end RegScript.CSource.Curves
