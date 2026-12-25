import WalkPolicyCall
import WalkReduction

/-! Ordinary and packed POLICY save the same registers around rs_byte.
  The kind occupies a different local byte in each case. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Selector

def args (op : Alu) (w : Registers) (slot : Nat) :=
  let t := put (put w 9 (op.plus (w 11) 0)) 11 (op.plus (w 2) slot)
  put (put t 19 (op.plus (w 12) 0)) 10 (op.plus (w 12) 0)

structure Code (code : List Insn) (start byte site slot : Nat) : Prop where
  setup : ∀ op w, runSegment code op 6 site w =
    runSegment code op 2 (site+4) (args op w slot)
  call : Replay.callTarget code (site+4) = some (address byte)
  test : ∀ w, runSegment code rv 1 (site+6) w =
    if w 10 = 0 then .tail (address (start+545)) w else .tail (address (site+7)) w

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len site slot : Nat) (b : UInt8) (m : RAM) : List UInt8 → Prop
  | [] => OperandStep text domain s v pc p len m none
  | kind::rest => ∃ cost w a, Frame domain v pc w a ∧ Outside v a m ∧
      OperandReader (v 12) p len a rest ∧ readLE a 1 (base v+slot) = kind.toNat ∧
      w 8 = lo b ∧ w 9 = v 11 ∧ w 18 = v 10 ∧ w 19 = v 12 ∧
      Link.AtPC text domain s cost (site+7) w a

variable {domain : Nat → Prop} {v w u : Registers}
  {pc p len start policy byte compact take site addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {b : UInt8} {d pos slot : Nat} {wire : List UInt8}

theorem Code.read (code : Code (loadLinked text 0) start byte site slot)
    (leaf : Link.Leaf text byte rsByteBytes) (exit_ : ScanExit text start)
    (hit : Link.AtPC text domain s fuel site w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (low : slot < 40)
    (dst : w 8 = lo b) (mode : w 11 = v 11) (rd : w 12 = v 12) (machine : w 18 = v 10) :
    Result text domain s v pc p len site slot b m bs := by
  have setup := code.setup rv w
  rw [Replay.direct_call code.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  let t := put (args rv w slot) 1 (address (site+6))
  have ready : Frame domain v pc t a := by
    unfold t args
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have saved : rv.plus (w 11) 0 = v 11 := by
    rw [mode]; exact Nat.mod_eq_of_lt (h.fits 11)
  have out : rv.plus (w 2) slot = base v+slot := by
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by have := h.top; have := h.fits 2; omega)
  obtain ⟨u, abi, live, status, back, suffix⟩ := ready.byte leaf call (next := site+6) rfl
    reader out low h input
  have test := code.test u
  have away := same.local (bs := bs) h low
  cases bs with
  | nil =>
    have zero : u 10 = 0 := status
    rw [if_pos zero] at test
    have result := exit_.packed (back.then_tail leaf.toImage (by decide) test) live
    rw [zero] at result
    exact ⟨_, away, result⟩
  | cons kind rest =>
    have one : u 10 = 1 := status
    rw [if_neg (by omega)] at test
    exact ⟨_, u, _, live, away, suffix, localByte.value, (abi 8 rfl).trans dst,
      (abi 9 rfl).trans saved, (abi 18 rfl).trans machine, (abi 19 rfl).trans reader,
      back.then_tail leaf.toImage (by decide) test⟩

theorem Code.enter (code : Code (loadLinked text 0) start byte (start+site) slot)
    (headers : Headers text bytes addr start)
    (sites : PolicySites text bytes addr start policy byte compact take)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 11)
    (low : slot < 40) (route : site = if d = 0 then 168 else 270) :
    Result text domain s v pc p len (start+site) slot b m bs := by
  have ordinary : ¬ early b :=
    (show ∀ i : Fin 256, i.val / 16 = 11 → ¬ early (UInt8.ofFin i) by
      unfold early; decide +kernel) b.toFin family
  have ne : b ≠ 0x50 := (no_control (b := b) (by rw [family]; decide)).1
  have ff : b ≠ 0xcf := no_cf (b := b) (by rw [family]; decide)
  have packed : handler b = 270 := by rw [handler, if_neg ne, if_neg ff, family]; rfl
  have normal : Pending d b := ⟨fun _ => ordinary, fun _ => by rw [packed]; decide⟩
  have dispatch : offset d b = site := by
    rw [route, offset, packed, commonHandler, if_pos family]
    simp [ne]
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input bound field pointer scan
    normal (fun _ => ⟨rom.toRodata, rom.protectedTable⟩)
  rw [dispatch] at hit
  exact code.read sites.scanner.curve.leaf sites.exit_ hit frame h (h.afterHeader input)
    h.consumedOutside low (keep 8 (by decide) (by decide) (by decide) (by decide))
    (keep 11 (by decide) (by decide) (by decide) (by decide))
    (keep 12 (by decide) (by decide) (by decide) (by decide))
    (keep 18 (by decide) (by decide) (by decide) (by decide))

end Selector

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
