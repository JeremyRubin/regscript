import ExecExtensionWordFrame

namespace RegScript.RV64.SailProof.ExtensionOp.Word

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

theorem Code.reader (code : Code (loadLinked text 0) start byte source)
    (image : Link.Image text) (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel start v m) (h : Input domain v pc p len m sel bs) :
    ∃ n t a, Link.AtPC text domain s n (start+12) t a ∧ State v t p len m a bs ∧
      t 9 = v 10 ∧ readLE a 1 (base v+23) = sel.toNat := by
  have := hit.fits 2 (by decide)
  have := h.top
  have := h.above
  have := h.below
  have := h.separate
  let w := put v 2 (base v)
  have pushed : Link.AtPC text domain s (fuel+4) (start+4) w (saved v m) := by
    apply hit.then_segment image (by decide)
    rw [code.push]
    dsimp only
    have sp : rv.plus (v 2) (2^64-48) = base v := by simp only [rv,add]; omega
    rw [sp]
    exact Link.Reaches.save (size := 48) (by omega) (fun x hx => (slots.inside x hx).2)
      (Link.Reaches.tail _ _ _ _)
  let t := put (args rv w) 1 (address (start+11))
  have next := pushed.then_tail image (by decide) (code.setup rv _)
  have entry : Link.AtPC text domain s (fuel+4+5+2) byte t (saved v m) :=
    next.then_tail image (by decide) (Replay.direct_call code.read _)
  have rd : t 10 = v 11 := by
    change rv.plus (rv.plus (v 11) 0) 0 = v 11
    simp only [show rv.plus (v 11) 0 = v 11 from Nat.mod_eq_of_lt (hit.fits 11 (by decide))]
  have dst : t 11 = base v+23 := Nat.mod_eq_of_lt (by change base v+23 < 2^64; omega)
  have live : Live v t (saved v m) := by
    refine ⟨rfl, Nat.mod_eq_of_lt (hit.fits 12 (by decide)), ?_,
      hit.saved (size := 48) (by decide) (fun x hx => (slots.inside x hx).2) (by decide)⟩
    intro i quiet sp other
    simp only [slots,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      not_or] at other
    have ne (j : Nat) (ok : volatile j = true) : i ≠ j := by rintro rfl; simp [quiet] at ok
    simp [t,args,w,put,other,sp,ne 10 rfl,ne 11 rfl,ne 12 rfl]
  have data : OperandReader (t 10) p len (saved v m) (sel::bs) := by
    rw [rd]
    exact h.data.keep (fun _ _ => saved.keep h.room (by omega))
  obtain ⟨_,steps,call,memory⟩ := entry
  obtain ⟨u,held,status,done,more,ready⟩ := verifier_byte leaf call memory
    (show t 1 = address (start+11) from rfl) (rd.symm ▸ h.reader) (fun _ => h.program)
    data (by omega)
  rw [rd,dst] at ready
  let a := operandByteRAM (v 11) (base v+23) len (sel::bs) (saved v m)
  have keep (i : Nat) (away : i ≠ base v+23)
      (cursor : i < v 11+16 ∨ v 11+24 ≤ i) : a i = saved v m i := by
    dsimp only [a, operandByteRAM, OperandReader.advance]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]
  have got : Link.AtPC text domain s (fuel+4+5+2+12) (start+11) u a :=
    ⟨done, steps.append more, ready⟩
  have branch := code.available u
  rw [status, if_neg (by simp)] at branch
  rw [rd] at data
  refine ⟨_,u,a,got.then_tail image (by decide) branch, ⟨live.keep held
    (fun i lo hi => keep i (by omega) (by omega)), data.byte _ (by omega) (by omega), ?_⟩,
    (held 9 rfl).trans (Nat.mod_eq_of_lt (hit.fits 10 (by decide))), read_store _ _ _ _ sel.toNat_lt⟩
  exact fun i lo hi => (keep i (by omega) hi).trans (saved.keep h.room (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Word
