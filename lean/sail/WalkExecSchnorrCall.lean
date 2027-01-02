import WalkExecSchnorrBytes
import WalkExecSchnorrLocal

/-! Prepare the policy call without moving the physical reader past the
next opcode. Source nibbles are checked by the normal selector reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.ShortSignature

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Call (domain : Nat → Prop) (v t : Registers) (pc start : Nat)
    (x y : UInt8) (h : RAM) : Prop extends Frame domain v pc t h where
  fits : ∀ i, t i < 2^64
  linkPC : t 1 = address (start+595)
  machine : t 10 = v 10
  reader : t 11 = t 2+24
  kind : t 12 = 36
  dst : t 13 = (0xb0+x/16).toNat%16
  localInput : OperandReader (t 11) (t 2+16) 3 h [x%16,y/16,y%16]

variable {domain : Nat → Prop} {v w : Registers} {pc p len start byte fuel policy : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : Bytes} {x y : UInt8}

theorem Code.enter (code : Code (loadLinked text 0) start policy)
    (read : Effect.Schnorr (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+183) w m)
    (frame : Frame domain v pc w m) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (x::y::bs)) (rd : w 12 = v 12)
    (machine : w 19 = v 10) (execute : w 8 = 0) :
    ∃ n t z, Link.AtPC text domain s n policy t z ∧ Call domain v t pc start x y z ∧
      OperandReader (v 12) p len z bs ∧ Outside v z m := by
  obtain ⟨_, u, a, next, live, ptr, one, first, second, rest, same⟩ :=
    bytes read leaf hit frame h input rd machine execute
  have ready := code.mode u
  rw [one, if_neg (by decide)] at ready
  have begin_ := next.then_tail leaf.toImage (by decide) ready
  have store := code.install leaf.toImage begin_ h live first second
  have setup := store.then_tail leaf.toImage (by decide) (code.setup rv _)
  have call := setup.then_tail leaf.toImage (by decide) (Replay.direct_call code.call _)
  let f := args rv u x.toNat y.toNat
  let t := put (put f 10 (rv.plus (u 19) 0)) 1 (address (start+595))
  let z := localReader a (u 2) x y
  have saved : Frame domain v pc t z :=
    ((localReader.live live).write 10 _ (by decide)).write 1 _ (by decide)
  have := live.top
  have := live.room
  have := h.room
  have := h.reader
  have := h.bytes
  have reader : t 11 = t 2+24 := Nat.mod_eq_of_lt (show u 2+24 < 2^64 by omega)
  refine ⟨_, t, z, call, ⟨saved, ?_, rfl, ?_, reader, rfl, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨_, _, ready, _⟩ := call
    exact saved.nested_fits h.fits (.refl _) ready
  · change rv.plus (u 19) 0 = v 10
    rw [ptr]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · exact (by decide +kernel : ∀ i : Fin 256,
      rv.right i.val 4 = (0xb0+UInt8.ofFin i/16).toNat%16) x.toFin
  · rw [reader]
    exact localReader.input (sp := u 2) (by omega)
  · exact rest.keep (fun i access => localReader.keep (by omega))
  exact fun i stack pos => (localReader.keep (by omega)).trans (same i stack pos)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.ShortSignature
