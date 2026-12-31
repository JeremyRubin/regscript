import ExecExtensionTrimBank

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


variable {region last : UInt8} {trim : Nat}

def entry (w : Registers) (start : Nat) (region : UInt8) :=
  put (put (put (put w 12 region.toNat) 10 (w 8)) 11 (w 18)) 1 (address (start+399))

theorem Route.launch (route : Route (loadLinked text 0) start trim)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+394) w m)
    (frame : Frame domain v w pc m) (tag : rv.mask (w 10) 255 = region.toNat) :
    Link.AtPC text domain s (fuel+3+2) trim (entry w start region) m ∧
      Frame domain v (entry w start region) pc m := by
  have setup := route.args rv w
  rw [tag,show rv.plus (w 8) 0 = w 8 from Nat.mod_eq_of_lt (hit.fits 8 (by decide)),
    show rv.plus (w 18) 0 = w 18 from Nat.mod_eq_of_lt (hit.fits 18 (by decide))] at setup
  refine ⟨(hit.then_tail image (by decide) setup).then_tail image (by decide)
    (Replay.direct_call route.call _), ?_⟩
  unfold entry
  iterate 4 refine Frame.put ?_ _ _ (by decide)
  exact frame

theorem Route.run (route : Route (loadLinked text 0) start trim)
    (code : Code (loadLinked text 0) trim word) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+394) w m)
    (frame : Frame domain v w pc m) (tag : rv.mask (w 10) 255 = region.toNat)
    (room : 96 ≤ w 2) (mapped : Mapped domain 96 (w 2-96))
    (above : v 2 ≤ w 18) (machineHigh : v 2 ≤ w 8) (poolHigh : v 2 ≤ pool)
    (info : Pool domain (w 8) pool banks m)
    (data : OperandReader (w 18) p len m (suffix region sel last bs))
    (idRow : rowPtr = pool + 24 * (region &&& 63).toNat)
    (bank : (region &&& 63).toNat < banks →
      Bank domain (entry w start region) rowPtr first cap count m ∧ (rowPtr+24 ≤ p ∨ p+len ≤ rowPtr))
    (words : ReadyWords text domain word byte source (entry w start region) m values)
    (input : Reader domain (entry w start region) p len) :
    ∃ n t z, Frame domain v t pc z ∧
      t 10 = (effect values region sel last banks first cap count).isSome.toNat ∧
      Link.AtPC text domain s n (start+502) t z ∧
      Effect (entry w start region) p len rowPtr m z bs
        (effect values region sel last banks first cap count) := by
  let u := entry w start region
  obtain ⟨launch,active⟩ := route.launch image hit frame tag
  have stack : Nested.Stack domain u 48 (start+399) := by
    refine ⟨rfl,room,by decide,?_⟩
    change Mapped domain 96 (w 2-48-48)
    rw [Nat.sub_sub]
    exact mapped
  have := frame.stack.top
  have := frame.sp
  have stackPtr : u 2 = w 2 := rfl
  have rd : u 11 = w 18 := rfl
  have mac : u 10 = w 8 := rfl
  obtain ⟨_,t,z,held,status,done,write⟩ := code.run (v := u) (region := region)
    (sel := sel) (last := last) (bs := bs) image launch stack rfl data info
      (by rw [mac]; omega) (by omega) idRow bank words input
  refine ⟨_,t,z,active.keep held ?_,status,done.then_tail image (by decide) (route.resume _),write⟩
  intro i lo hi
  change Effect u p len rowPtr m z bs _ at write
  cases outcome : effect values region sel last banks first cap count with
  | none =>
    rw [outcome] at write
    exact write i (by omega) (by omega)
  | some pair =>
    rw [outcome] at write
    exact write.2.2.2 i (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
