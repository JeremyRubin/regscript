import WalkExtendedCode

/-! Read one extension field. On success all other local bytes survive,
including the stream header saved across the following calls. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

def buf (v : Registers) (pos : Nat) := v 2-4016+pos

def ReadResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc p len start site pos : Nat) (a m : RAM) : List UInt8 → Prop
  | [] => OperandStep text domain s v pc p len m none
  | b::bs => ∃ fuel t c, Scan domain v u t pc p len start c m bs ∧
      readLE c 1 (buf v pos) = b.toNat ∧
      (∀ i, i < 3800 → i ≠ pos → readLE c 1 (buf v i) = readLE a 1 (buf v i)) ∧
      Link.AtPC text domain s fuel (site+5) t c

theorem Shared.read {fail : Nat} (r : Shared text start ext byte take)
    (call : ByteCall (loadLinked text 0) byte site pos fail)
    (failure : fail = ext+529 ∨ fail = ext+530) (low : pos < 3800)
    (hit : Link.AtPC text domain s fuel site w a)
    (h : Scan domain v u w pc p len start a m bs) :
    ReadResult text domain s v u pc p len start site pos a m bs := by
  have setup := call.setup rv w
  rw [Replay.direct_call call.call] at setup
  have first := hit.then_tail r.exit_.image (by decide) setup
  let z := put (loadArgs rv w pos) 1 (address (site+4))
  have live : Scan domain v u z pc p len start a m bs :=
    ((h.write 11 _ rfl).write 10 _ rfl).write 1 _ rfl
  have rd : z 10 = v 12 := by
    change rv.plus (w 18) 0 = v 12
    rw [h.reader]
    exact Nat.mod_eq_of_lt (h.caller.fits 12)
  have dst : z 11 = buf v pos := h.addr low
  have := h.caller.room
  have := h.caller.reader
  have := h.caller.bytes
  have := h.caller.fits 2
  have slot : buf v pos = v 2-4016+pos := rfl
  change Link.AtPC text domain s (fuel+4) byte z a at first
  obtain ⟨_, steps, entry, memory⟩ := first
  have header : Mapped domain 24 (z 10) := rd.symm ▸ h.caller.header
  have input : OperandReader (z 10) p len a bs := rd.symm ▸ h.input
  obtain ⟨t, abi, status, done, more, ready⟩ := verifier_byte r.byte_ entry memory
    (pc := site+4) (show z 1 = address (site+4) from rfl) header (fun _ => h.caller.program)
    input (by omega)
  rw [rd, dst] at ready
  have back : Link.AtPC text domain s (fuel+4+12) (site+4) t
      (operandByteRAM (v 12) (buf v pos) len bs a) := ⟨done, steps.append more, ready⟩
  have test := call.test t
  cases bs with
  | nil =>
    change t 10 = 0 at status
    rw [if_pos status] at test
    have stop := back.then_tail r.exit_.image (by decide) test
    have kept := live.toLive.keep abi h.input (fun _ _ _ => rfl)
    rcases failure with rfl | rfl
    · exact r.reject stop kept
    have out := kept.finish r.common.layout r.exit_ stop
    rw [status] at out
    exact ⟨a, h.away, out⟩
  | cons b bs =>
    change t 10 = 1 at status
    rw [if_neg (by omega)] at test
    have next := back.then_tail r.exit_.image (by decide) test
    have suffix := h.input.byte (buf v pos) (by omega) (by omega)
    have kept := live.toLive.keep abi suffix (by
      intro i away cursor
      rw [store_outside _ _ _ _ _ (by omega)]
      exact store_outside _ _ _ _ _ cursor)
    refine ⟨_, t, _, ⟨kept, (abi 18 rfl).trans live.reader, by rw [abi 19 rfl]; exact live.scan⟩,
      read_store _ _ _ _ b.toNat_lt, ?_, next⟩
    intro i bound ne
    apply read_same
    intro j lo hi
    unfold buf at lo hi
    rw [store_outside _ _ _ _ _ (by omega)]
    exact store_outside _ _ _ _ _ (by omega)

theorem prepend (field : UInt8)
    (out : OperandStep text domain s v pc p len m (Wire.fixed k bs)) :
    OperandStep text domain s v pc p len m (Wire.fixed (k+1) (field::bs)) := by
  rw [fixed_span] at out ⊢
  rw [List.length_cons]
  split at out
  · rw [if_pos (by omega), List.drop_succ_cons]
    exact out
  rw [if_neg (by omega)]
  exact out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
