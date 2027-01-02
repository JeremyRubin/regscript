import WalkExecAllOrdinaryCore
import WalkExecAllBank
import WalkExecAllBaseBodies
import WalkExecAllEffect

/-! Ordinary packed operations enter their linked bodies with the
  operand reader positioned after the kind byte. The scanner gives
  the route, including for instructions with destination 15. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl CSource.ReleaseFrame

variable {e : Main} {k : Scope} {pos : Nat} {b kind : UInt8} {ops rest : Bytes}
  {effects : ReleaseControl.Effects State} {defs : List Routine} {data : Payload}
  {byte policy slice product bank route : Nat} {sites : BaseSites}

def PackedBody (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (route pc : Nat) (k : Scope) (pos : Nat) (b kind : UInt8)
    (ops rest : Bytes) :=
  ∀ {st s a z work calls cursor w m},
    Paid e (invariant e data) k pos b (kind::(ops ++ rest)) st s a z work calls cursor w →
    BeforeArgs e.v m a →
    PackedEntry e route pc k pos b kind (ops ++ rest) s w m (Batch.unitCost work) (calls+1) →
    Run (e.model (invariant e data) effects defs) s
      (effects.ordinary k.ids pos b (kind::ops) (dispatchState st))
      (e.live (invariant e data) k (pos+1+(kind::ops).length) rest)

structure SliceBodies (e : Main) (data : Payload) (effects : ReleaseControl.Effects State)
    (defs : List Routine) (sites : BaseSites) : Prop where
  short : BaseBody e data effects defs sites 3
  extended : ∀ {k pos b kind form ops rest}, handler b = 241 → b.toNat / 16 = 11 →
    PackedPolicy.target kind = 390 → ReleaseSliceFields.policyForm kind = some form →
    ReleaseSliceFields.frame form [kind] (ops ++ rest) = some (.op (kind::ops) rest) →
    PackedBody e data effects defs 390 sites.slice k pos b kind ops rest

private theorem PackedBody.step
    (body : PackedBody e data effects defs route (packedHandler policy slice product bank route)
      k pos b kind ops rest)
    (address : e.addr = 0x1bca0)
    (packed : PackedCode e.text e.start byte policy slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (family : b.toNat / 16 = 11) (target : PackedPolicy.target kind = route)
    (live : route ≠ 154) (ordinary : route ≠ 565) (specific : route ≠ 621) :
    OrdinaryStep e data effects defs k pos b (kind::ops) rest := by
  intro st s a z work calls cursor w paid
  obtain ⟨m, writes, hit⟩ := paid.enterPacked address packed entry space family target live
    (fun eq => (ordinary eq).elim) (overlong_route target specific _)
  exact body paid writes hit

private theorem timelockKind (assigned : ReleaseEffectFields.kind b = some kind)
    (verify : b ≠ 0x52) (curve : kind ≠ 35) :
    kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29 := by
  unfold ReleaseEffectFields.kind at assigned
  split at assigned <;> simp_all

theorem LinkedBase.other {svc : Link.Services}
    (known : LinkedBase e data effects defs sites)
    (slices : SliceBodies e data effects defs sites)
    (links : BaseLinks e.text e.bytes e.addr e.start sites)
    (address : e.addr = 0x1bca0)
    (packed : PackedCode e.text e.start byte policy sites.slice product bank)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (extension : ExtensionBody svc e data effects defs)
    (path : ServiceBaseBody svc e data effects defs sites 7)
    (chain : ServiceBaseBody svc e data effects defs sites 14)
    (sighash : ∀ {k pos b tag rest}, b.toNat / 16 = 13 → UInt8.toNat tag ≤ 47 →
      ServiceOrdinaryStep svc e data effects defs k pos b [tag] rest)
    (load : ∀ {k pos b args rest}, Effect.handles b → ReleaseEffectFields.kind b = some 35 →
      ReleaseEffectFields.frame 35 (args ++ rest) = some (.op args rest) →
      ServiceOrdinaryStep svc e data effects defs k pos b args rest)
    (timelock : ∀ {k pos b kind sel rest}, Effect.handles b → ReleaseEffectFields.kind b = some kind →
      (kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) →
      OrdinaryStep e data effects defs k pos b [sel] rest)
    (short : ∀ {k pos x y rest},
      ServiceOrdinaryStep svc e data effects defs k pos 0x54 [x,y] rest)
    (signature : ∀ {k pos} {b l r msg : UInt8} {rest}, b.toNat / 16 = 11 →
      ServiceOrdinaryStep svc e data effects defs k pos b [36,l,r,msg] rest) :
    OrdinaryOther svc e data effects defs := by
  constructor
  · exact extension
  · intro k pos b args rest go fields
    exact BaseStep.paid (known.step path chain slices.short links go) links.reads.toBaseDispatch
      entry go fields
  · exact sighash
  · intro k pos b kind args rest _ family assigned verify read
    by_cases curve : kind = 35
    · subst kind
      exact load family assigned read
    have which := timelockKind assigned verify curve
    unfold ReleaseEffectFields.frame at read
    rw [if_pos curve] at read
    obtain ⟨sel,rfl⟩ := List.length_eq_one_iff.mp (fixedWidth read)
    exact PaidStep.services (timelock family assigned which)
  · intro k pos b kind form ops rest go family target tag read
    exact PackedBody.step (slices.extended go family target tag read) address packed entry space
      family target (by decide) (by decide) (by decide)
  · exact short
  · intro k pos b ops rest _ family width
    obtain _ | ⟨l, tail⟩ := ops
    · simp at width
    obtain _ | ⟨r, tail⟩ := tail
    · simp at width
    obtain ⟨msg,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj (Nat.succ.inj width))
    exact signature family

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
