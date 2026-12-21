import RegScript.CSource.Policy.Installed
import RegScript.ReleasePolicy

namespace RegScript.CSource.Curves
open VM ReleaseMachine

/-- The provider receives the descriptor and the installed RsCurve
at their respective call sites. No curve is captured at verification. -/
def services (host : Host) : Provider where
  domain
    | width :: fields => host.domain width.toNat fields
    | [] => false
  schnorr arg := host.schnorr (CurveLoad.installed arg)

theorem services_domain (host : Host) (width : UInt8) (fields : Bytes) :
    (services host).domain (width :: fields) = host.domain width.toNat fields := rfl

theorem services_schnorr (host : Host) (arg : CurveArg) :
    (services host).schnorr arg = host.schnorr (CurveLoad.installed arg) := rfl

/-- The C descriptor length is one plus the exact size just consumed by
rs_take. The byte width is kept separately from the six encoded fields. -/
def loadDeclared (host : Host) : Op Unit := do
  let cfg := loading
  let byte ← ReleaseReaders.codeByte
  let w := byte.toNat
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
    guard ((services host).domain (byte :: fields))
    setCurve (.explicit w fields)

theorem loadDeclared_eq (host : Host) : loadDeclared host = ReleaseMachine.curve true host := by
  simp only [loadDeclared,ReleaseMachine.curve,services_domain,loading_eq,ReleaseEffects.choose_eq,ReleaseMachine.effects,
    ReleaseEffects.compactCode_eq,ReleaseEffects.takeCode_eq,ReleaseReaders.codeByte_eq,
    ReleaseReaders.compactCode_eq,ReleaseReaders.takeCode_eq,Nat.pow_two,Nat.mul_assoc,Nat.reduceAdd]
  rfl

end RegScript.CSource.Curves
