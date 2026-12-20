import RegScript.CSource.Header.PolicyPaths

namespace RegScript.CSource.PolicyScan
open ReleaseFrame (scanPolicyFormat)

def execute (max : Nat) (kind : UInt8) (memory : Bytes) (r : Reader) : Result :=
  (select kind).bind fun body => run (services max memory) body {reader := r}

private theorem literal_eq {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (max : Nat) (fits : sizeMax ≤ max)
    (kind : UInt8) (shape : (scanPolicyFormat kind).toNat = 4) :
    arm (services max memory) 4 r = some (PolicyRead.scan kind memory r) := by
  rw [literal,PolicyRead.scan,shape]
  simp only [services,PolicyRead.compact_step live]
  cases VM.readCompact (r.unread memory) with
  | none => rfl
  | some p =>
    obtain ⟨n,tail⟩ := p
    have bound : (r.skip (Wire.compactWidth n)).len ≤ max := Nat.le_trans live.fits fits
    simp only [Option.map_some,Option.bind_some]
    rw [LiteralIR.skip_eq _ _ _ bound]
    rfl

/-- For every live call the selected path has a defined result.
The inner option is absent exactly on rejection. The cursor on
a marker is retained until the enclosing header handles it. -/
theorem execute_eq {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (max : Nat) (fits : sizeMax ≤ max) (kind : UInt8) :
    execute max kind memory r = some (PolicyRead.scan kind memory r) := by
  rw [execute,select_eq]
  change arm (services max memory) (scanPolicyFormat kind).toNat r = _
  have all : ∀ i : Fin 256, let k := (scanPolicyFormat i.val.toUInt8).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by decide +kernel
  have range : let k := (scanPolicyFormat kind).toNat
      k < 4 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    simpa using all ⟨kind.toNat,kind.toNat_lt⟩
  rcases range with small | lit | load | sig | other
  · rw [fixed _ _ small,PolicyRead.scan]
    split <;> first | omega | rfl
  · rw [lit]
    exact literal_eq live max fits kind lit
  · rw [load,curve,PolicyRead.scan,load]
    rfl
  · rw [sig,site,PolicyRead.scan,sig]
    rfl
  · rw [other,marker,PolicyRead.scan,other]
    rfl

end RegScript.CSource.PolicyScan
