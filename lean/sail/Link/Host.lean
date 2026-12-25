import Link.Image
import RegScript.RVSpills

/-! Realize a host return on the finite Sail memory map. The call
  site specifies which RAM updates and return values it admits.
  This lemma supplies a witness for each such result. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu}
  {w : Registers} {m : RAM} {pc fuel p : Nat}

theorem AtPC.hostReturn (hit : AtPC text domain s fuel pc w m) (a : RAM) (fits : p < 2^64) :
    ∃ back t, Ready back t (BitVec.ofNat 64 (w 1)) ∧ Covers back a domain ∧
      Restores w t ∧ t 10 = p := by
  classical
  obtain ⟨u, _, ready, ram⟩ := hit
  let update (k : Nat) (byte : BitVec 8) := if domain k then (a k).toBitVec else byte
  let changed := {u with mem := u.mem.map update}
  have data : Covers changed a domain := by
    intro k inside
    simp only [changed, update, Std.ExtHashMap.getElem?_map, ram k inside, Option.map_some, if_pos inside]
  have start : Ready changed w (ptr pc) :=
    ⟨⟨ready.isa, ready.mode, ready.security⟩, ready.gprs, ready.here⟩
  have returnPC := ((start.stage (BitVec.ofNat 64 (w 1))).write 10 (BitVec.ofNat 64 p)).tick.2
  refine ⟨_, _, returnPC, data, ?_, ?_⟩
  · intro k _ quiet
    have free : k ≠ 10 := by simp [volatile] at quiet; omega
    exact if_neg free
  exact Nat.mod_eq_of_lt fits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
