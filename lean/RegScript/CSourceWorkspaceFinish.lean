import RegScript.CSourceVerify

namespace RegScript.CSource.Verify
open Host Native VM

elab "workspaceLines!" file:str name:str : term => do
  let body ← clangDefinition name.getString (← Lean.getFileName) file.getString
  return Lean.toExpr (body.splitOn "\n")

/-- Freeing overflow cells does not write the error field. The optional
external finalizer runs before rs_workspace_finish checks that field. -/
private def workspaceCode (expectsOK : Bool) : List String := [
  "_Bool rs_workspace_finish(RsWorkspace *w) {", "    if (w->overflow) {",
  "        for (size_t i = 0; i < w->overflow_capacity; ++i)",
  "            free(w->overflow[i]);", "        free(w->overflow);",
  "        w->overflow = ((void *)0);", "        w->overflow_capacity = 0;", "    }",
  "    if (w->external)", "        w->external->finish(w);",
  "    return w->error " ++ (if expectsOK then "==" else "!=") ++ " RS_WORKSPACE_OK;", "}"]

private def importedFinish : { query : Bool //
    workspaceLines! "workspace.c" "rs_workspace_finish" = workspaceCode query } :=
  ⟨true, by decide +kernel⟩

/-- An external clear is called only after the hash-cell store has been
dirtied. A failed clear sets the error if no earlier error was recorded. -/
private def cleanupCode (onlyDirty : Bool) : List String := [
  "static void finish(RsWorkspace *w) {", "    HashCells *cells = w->external_state;",
  "    cells->dispatch = 0;", if onlyDirty then "    if (cells->dirty) {" else "    {",
  "        if (!cells->store.clear(cells->store.user) && w->error == RS_WORKSPACE_OK)",
  "            w->error = RS_WORKSPACE_BACKEND;", "        cells->dirty = 0;", "    }", "}"]

private def importedCleanup : { dirty : Bool // workspaceLines! "hash_cells.c" "finish" = cleanupCode dirty } :=
  ⟨true, by decide +kernel⟩

/-- Observe only whether the error is OK, which is exactly the bit read at
the final return. No side effect of a successful external clear repairs an
earlier storage error. -/
def finishWorkspace (external : Option (Bool → Bool)) (errorOK : Bool) : Bool :=
  ((external.map (· errorOK)).getD errorOK) == importedFinish.val

def finishHashCells (dirty cleared errorOK : Bool) : Bool :=
  if !importedCleanup.val || dirty then cleared && errorOK else errorOK

theorem memory_finish (errorOK : Bool) : finishWorkspace none errorOK = errorOK := by
  cases errorOK <;> rfl

theorem hash_cells_finish (dirty cleared errorOK : Bool) :
    finishWorkspace (some (finishHashCells dirty cleared)) errorOK =
      (errorOK && (!dirty || cleared)) := by
  cases errorOK <;> cases cleared <;> cases dirty <;> rfl

/-- The same READ r0,33 / VERIFY r0 fixture used in the hash-cell
workspace test. Both paths authenticate exactly the same items. -/
def spillWitness : List Bytes :=
  [(List.replicate 33 0x11), [0, 33, 0xb0, 0x13, 0], 0xe9 :: List.replicate 32 0]

theorem cleanup_receipts (ctx : Context) (walks : Walks) (scratch : Scratch) :
    Admission.prepareCall 64 (fun _ => true) (fun _ => some ctx) spillWitness = some (75, ctx) ∧
    verifyEnvelope (fun _ => some ctx) spillWitness = ⟨true, 7, 949⟩ ∧
    run walks scratch 64 (fun _ => true) (fun _ => some ctx) spillWitness
        (finishWorkspace (some (finishHashCells true false)) true) = ⟨false, 0, 0⟩ := by
  constructor
  · rfl
  refine ⟨?_, failed_finish ..⟩
  let e : Envelope := ⟨List.replicate 33 0x11, [0, 33, 0xb0, 0x13, 0], List.replicate 32 0, none⟩
  have admitted : admitEnvelope (fun _ => some ctx) spillWitness = some (e, ctx) := rfl
  unfold verifyEnvelope
  rw [admitted]
  change Receipt.ofLeaf 956 (Execute.evalLeaf ctx e.program e.stream 956) = _
  rw [Execute.evalLeaf_eq _ _ _ _ (by decide +kernel)]
  have parsed : Wire.scan e.program = .program [.op 0 0 [33], .op 2 0xb0 [0x13, 0]] := rfl
  rw [VM.evalLeaf, parsed]
  simp +decide [e, execCode, execInstr, Machine.debit, Machine.read, Machine.write, base, policy,
    guard, Machine.source, units, VM.finish, Receipt.ofLeaf, scriptTruthy, pure, bind]

end RegScript.CSource.Verify
