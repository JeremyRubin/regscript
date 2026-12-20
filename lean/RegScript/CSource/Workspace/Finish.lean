import RegScript.CSource.Workspace.Cleanup

namespace RegScript.CSource.Workspace
open RestrictedC.Verifier RestrictedC.Verifier.Workspace

set_option maxRecDepth 8192

private def checked (error : Nat) : Value :=
  .num ((Value.num ((error % 2^32 == 0).toNat)).truth.toNat)

private theorem checked_eq (e : UInt32) : checked e.toNat = .num ((e.toNat == 0).toNat) := by
  rw [checked,Nat.mod_eq_of_lt e.toNat_lt]
  cases e.toNat == 0 <;> rfl

theorem resident_finish (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    finish a c bytes (initialFields slots) = some ⟨.num 1,initialFields slots,[]⟩ := by
  rw [finish,finish_recovered]
  rfl

theorem resident_error (a : Allocator) (c : Cleanup) (bytes slots : Nat) :
    query a c bytes (initialFields slots) = some ⟨.num 0,initialFields slots,[]⟩ := by
  rw [query,error_recovered]
  rfl

def tableFields (c : Cleanup) (external : Bool) (e : UInt32) (rest : Store) : Store :=
  [("overflow",.table),("overflow_capacity",.num c.cells.length),
   ("external",if external then .external else .null),("error",.num e.toNat)] ++ rest

def cleared (fields : Store) : Store :=
  writeField "overflow_capacity" (.num 0) (writeField "overflow" .null fields)

def releases (c : Cleanup) : List Event :=
  c.cells.map (fun v => .release (cellPtr v)) ++ [.release .table]

private def prefixOf : List Stmt :=
  match (code rsWorkspaceFinish).body with
  | .block xs => xs.dropLast
  | _ => []

private def firstBlock : List Stmt :=
  match prefixOf with
  | .branch _ (.block xs) _ :: _ => xs
  | _ => []

private def frame (bytes : Nat) (fields : Store) : State :=
  {params := [("w",.base bytes)], fields}

private theorem loop (a : Allocator) (c : Cleanup) (bytes : Nat)
    (external : Bool) (e : UInt32) (rest : Store) (bound : c.cells.length < 2^64) :
    let s := frame bytes (tableFields c external e rest)
    cleanup a c s (firstBlock.headD .absent) =
      some (s,c.cells.map fun v => .release (cellPtr v)) := by
  intro s
  change ((guard (c.cells.length = c.cells.length ∧ c.cells.length < 2^64) : Option Unit) >>=
    fun _ => some (s,(c.cells.drop 0).map fun v => Event.release (cellPtr v))) = _
  simp [guard,bound]

private theorem table (a : Allocator) (c : Cleanup) (bytes : Nat)
    (external : Bool) (e : UInt32) (rest : Store) (bound : c.cells.length < 2^64) :
    let fields := tableFields c external e rest
    cleanup a c (frame bytes fields) (prefixOf.headD .absent) =
      some (frame bytes (cleared fields),releases c) := by
  intro fields
  change effects a c (frame bytes fields) (firstBlock.headD .absent :: firstBlock.drop 1) = _
  rw [effects,loop a c bytes external e rest bound]
  rfl

private def complete (a : Allocator) (first : Option Effect) : Option (Result Value) := do
  let (s,trace) ← first
  let .block body := (code rsWorkspaceFinish).body | none
  let .ret ret ← body.getLast? | none
  return ⟨← eval a s ret,s.fields,trace⟩

def afterCallback (c : Cleanup) (fields : Store) : Store :=
  writeField "error" (.num (c.callback fields).toNat) fields

/-- Release every cell (including null entries) and then the index.
The callback sees the stores clearing the index and capacity. The
return value reflects its new error, even if the old code was OK. -/
theorem table_finish (a : Allocator) (c : Cleanup) (bytes : Nat)
    (external : Bool) (e : UInt32) (rest : Store) (bound : c.cells.length < 2^64) :
    let fields := tableFields c external e rest
    let empty := cleared fields
    let status := if external then c.callback empty else e
    finish a c bytes fields = some ⟨.num (status.toNat == 0).toNat,
      if external then afterCallback c empty else empty,
      releases c ++ (if external then [.callback empty] else [])⟩ := by
  intro fields empty status
  rw [finish,finish_recovered,← checked_eq status]
  change complete a (effects a c (frame bytes fields)
    (prefixOf.headD .absent :: prefixOf.drop 1)) = _
  rw [effects,table a c bytes external e rest bound]
  cases external <;> rfl

theorem without_table (a : Allocator) (c : Cleanup) (bytes : Nat)
    (external : Bool) (e : UInt32) (rest : Store) :
    let fields : Store := ("overflow",.null) ::
      ("external",if external then .external else .null) :: ("error",.num e.toNat) :: rest
    let status := if external then c.callback fields else e
    finish a c bytes fields = some ⟨.num (status.toNat == 0).toNat,
      if external then afterCallback c fields else fields,
      if external then [.callback fields] else []⟩ := by
  intro fields status
  rw [finish,finish_recovered,← checked_eq status]
  cases external <;> rfl

end RegScript.CSource.Workspace
