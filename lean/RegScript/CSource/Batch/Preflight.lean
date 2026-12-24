import RegScript.CSource.Walk.Main
import RegScript.CSource.Batch.Peak
import RegScript.CSourceReleaseScan
import RegScript.CSourceDeclaredPreflight

namespace RegScript.CSource.BatchScratch
open ReleaseControl (Directory)

/-- Cursor slots are fixed before either pass. The main walk consumes
no input or age state, including along the early marker path. -/
def preflight (scratch : Driver.Scratch) (d : Directory) : Option (Driver.Status × Nat) :=
  let decoder := ReleaseScan.decoder d none
  (ScanEngine.run decoder d.main (74*d.main.length+2) (Walk.start d.main scratch ())).map
    fun p => (p.1,d.cursorBanks.length)

theorem preflight_status (scratch : Driver.Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    preflight scratch d = some (DeclaredBody.classify scratch d,d.cursorBanks.length) := by
  obtain ⟨_,h,_⟩ := ScanEngine.run_eq (ReleaseScan.decoder d none) d.main scratch () size
  simp only [preflight,h,Option.map_some,DeclaredBody.classify,DeclaredBody.scanStatus,
    ScanEngine.classify_eq _ _ _ _ size]

theorem preflight_trace (scratch : Driver.Scratch) (d : Directory) (size : d.main.length ≤ 4000000) :
    ∃ t, preflight scratch d = some (DeclaredBody.classify scratch d,d.cursorBanks.length) ∧
      Walk.Returned (ScanEngine.step (ReleaseScan.decoder d none) d.main) (Walk.start d.main scratch ())
        (DeclaredBody.classify scratch d,t) := by
  obtain ⟨raw,t,walk,_,eq⟩ := ReleaseScan.callsWalk d none d.main scratch () size
  rw [eq, ← DeclaredBody.classify_eq _ _ size] at walk
  exact ⟨t,preflight_status scratch d size,walk⟩

theorem preflight_eq (scratch : Driver.Scratch) (d : Directory) (code : List ReleaseControl.Instr)
    (size : d.main.length ≤ 4000000) (parsed : ReleaseControl.scan d none d.main = .code code) :
    preflight scratch d = some (.complete,d.cursorBanks.length) := by
  rw [preflight_status _ _ size, DeclaredBody.classify_eq _ _ size, parsed]
  rfl

end RegScript.CSource.BatchScratch
