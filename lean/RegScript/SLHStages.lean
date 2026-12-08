import RegScript.SLHPrelude

namespace RegScript.SLH
open VM Wire Proof SLH128s

/-- The actual states on a successful run, including the root comparison
at byte 197. All stages run with the original program's execution frame. -/
structure VerificationStages (ctx : Context) (k w msg : Bytes) (funds : Nat) where
  pre : Machine
  fors : Machine
  tree : Machine
  entry : ForsEntry pre (w.take 64) ((w.drop 64).take 64) (w.drop 128)
    (messageDigest (w.take 16) ((w.drop 64).take 64) ((w.drop 128).take 16) msg)
  preludeRun : execCode ctx (.start (program k) (code k)) (prelude k)
    {stream := w, work := funds} = some pre
  forsRun : execCode ctx (.start (program k) (code k)) [.loop 14 16 forsBody, forsCompress]
    pre = some fors
  treeRun : execInstr ctx (.start (program k) (code k)) (.loop 7 77 layerBody) fors = some tree
  comparison : tree.registers 13 = tree.registers 5

private theorem compared_roots (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (run : execInstr ctx frame compareRoot s = some t) : s.registers 13 = s.registers 5 := by
  have vc : instrVC ctx frame False compareRoot (fun _ => True) s := by
    rw [instrVC_correct, run]
    trivial
  simp (config := {decide := true}) [compareRoot, instrVC, base, Machine.source, observe_bind,
    observe_debit, observe_guard, observe.eq_2] at vc
  exact vc.2.2

theorem accepted_stages (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program k) w funds).isSome) :
    ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      Nonempty (VerificationStages {ctx with sha256 := Hash.sha256} k w msg funds) := by
  obtain ⟨msg, mid, lookup, size, hashRun, _, _, digest⟩ :=
    accepted_messageDigest ctx k w hk funds accepted
  have hw := accepted_stream_length _ _ _ hk _ accepted
  let c := {ctx with sha256 := Hash.sha256}
  let f := ExecFrame.start (program k) (code k)
  rw [evalLeaf, scan_program k hk] at accepted
  change ((execCode c f (code k) {stream := w, work := funds}).bind finish).isSome at accepted
  have splitCode : code k = prelude k ++ ([.loop 14 16 forsBody, forsCompress] ++
      [.loop 7 77 layerBody, compareRoot]) := rfl
  rw [splitCode, execCode_append] at accepted
  cases preRun : execCode c f (prelude k) {stream := w, work := funds} with
  | none => simp [preRun] at accepted
  | some pre =>
    rw [preRun, Option.bind_some, execCode_append] at accepted
    cases forsRun : execCode c f [.loop 14 16 forsBody, forsCompress] pre with
    | none => simp [forsRun] at accepted
    | some fors =>
      rw [forsRun, Option.bind_some] at accepted
      simp only [execCode] at accepted
      cases treeRun : execInstr c f (.loop 7 77 layerBody) fors with
      | none => simp [treeRun] at accepted
      | some tree =>
        cases cmp : execInstr c f compareRoot tree with
        | none => simp [treeRun, cmp] at accepted
        | some final =>
          have start := prelude_state ctx k w msg hk hw funds mid pre lookup hashRun digest preRun
          rw [digest] at start
          exact ⟨msg, lookup, size, ⟨⟨pre, fors, tree, start, preRun, forsRun, treeRun,
            compared_roots _ _ _ _ cmp⟩⟩⟩

end RegScript.SLH
