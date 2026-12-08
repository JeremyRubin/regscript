import RegScript.SLHForsExecution
import RegScript.SLHHypertreeExecution
import RegScript.SLHStages

namespace RegScript.SLH
open VM SLH128s

/-- The actual verifier's extracted result, stated for the two arbitrary
64-byte fields in the witness. This also covers noncanonical openings. -/
theorem accepted_computedRoot (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program k) w funds).isSome) :
    ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      computedRoot (w.take 64) ((w.drop 64).take 64) msg (w.drop 128) =
        (((w.drop 64).take 64).drop 16).take 16 := by
  have hw := accepted_stream_length _ _ _ hk _ accepted
  obtain ⟨msg, lookup, size, ⟨stages⟩⟩ := accepted_stages ctx k w hk funds accepted
  let pad := w.take 64
  let header := (w.drop 64).take 64
  let sig := w.drop 128
  let digest := messageDigest (w.take 16) header (sig.take 16) msg
  let tree := bits digest 170 54
  let leaf := bits digest 231 9
  have hp : pad.length = 64 := by simp [pad, hw]
  have hs : sig.length = 7856 := by simp [sig, hw]
  have hd : digest.length = 30 := by simp [digest, messageDigest]
  have ht : tree < 2^54 := Nat.mod_lt _ (by decide)
  have hl : leaf < 512 := Nat.mod_lt _ (by decide)
  have fs := fors_execution ctx _ _ _ pad header sig digest hp hs hd stages.entry stages.forsRun
  have nodeSize : (forsRoot pad digest sig tree leaf).length = 16 := hash16_length _
  obtain ⟨pub, calculated⟩ := hypertree_exec ctx _ pad _ sig _ tree leaf _ _
    hp hs nodeSize ht hl fs stages.treeRun
  have hash := calculated.symm.trans (stages.comparison.trans pub)
  refine ⟨msg, lookup, size, ?_⟩
  simpa only [computedRoot, element, Nat.mul_zero, List.drop_zero, pad, List.take_take,
    (show min 16 64 = 16 by decide), digest, header, sig, tree, leaf] using hash

end RegScript.SLH
