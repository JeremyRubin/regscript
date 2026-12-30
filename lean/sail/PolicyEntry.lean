import BaseSkip
import Link.Rodata
import RegScript.CSourceReleaseFrame

/-! The 47 signed table entries of scan_policy select the release
  scanner format. The guard handles the remaining byte values. -/
namespace RegScript.RV64.SailProof.Policy

open Verifier Base CSource.ReleaseFrame

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def route : Nat → Nat
  | 0 => 17
  | 1 => 14
  | 2 => 16
  | 3 => 37
  | 4 => 39
  | 6 => 26
  | _ => 21

def target (i : Fin 47) := route (scanPolicyFormat i.val.toUInt8).toNat
def slot (i : Fin 47) := 0x198f8 + 4 * i.val

structure Table (domain : Nat → Prop) (start : Nat) (m : RAM) : Prop where
  mapped : Mapped domain 188 0x198f8
  words : ∀ i : Fin 47, readLE m 4 (slot i) = address (start + target i)
  small : ∀ i : Fin 47, address (start + target i) < 2^31

def opened (v : Registers) :=
  put (put (put (put v 2 (base v)) 11 (v 11)) 13 46) 12 2

def jumped (op : Alu) (w : Registers) (dest : Nat) :=
  let offset := op.left (w 11) 2
  let t := put (put w 11 offset) 13 0x1a000
  let addr := op.plus 0x1a000 (2^64-1800)
  let t := put (put t 13 addr) 11 (op.plus addr offset)
  put (put t 13 (op.signed 32 dest)) 11 (op.plus 0 0)

structure Entry (code : List Insn) (start : Nat) : Prop where
  enter : ∀ op v, runSegment code op 7 start v =
    let sp := op.plus (v 2) (2^64-32)
    let k := op.mask (v 11) 255
    let t := put (put (put (put v 2 sp) 11 k) 13 (op.plus 0 46)) 12 (op.plus 0 2)
    Spill.save op v sp
      (if op.plus 0 46 < k then .tail (address (start+21)) t
       else .tail (address (start+7)) t) slots
  jump : ∀ op w, runSegment code op 7 (start+7) w =
    .read 4 (op.plus (op.plus (op.plus 0x1a000 (2^64-1800)) (op.left (w 11) 2)) 0) fun dest =>
      let t := jumped op w dest
      dispatch code.length (jalrTarget (t 13) 0) t (runSegment code op 0)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {m a : RAM} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}

theorem Table.of_rodata (rom : Link.Rodata domain 0x19890 bytes m)
    (within : 292 ≤ bytes.length)
    (eq : ∀ i : Fin 47, readLE (Link.dataBytes bytes) 4 (104 + 4 * i.val) =
      address (start + target i) ∧ address (start + target i) < 2^31) :
    Table domain start m := by
  refine ⟨fun i lo hi => rom.mapped i (by omega) (by omega), ?_, fun i => (eq i).2⟩
  intro i
  have load := rom.load (offset := 104 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at load
  exact load.2.trans (eq i).1

theorem Table.saved (h : Table domain start m) (r : Resources domain v p len pc)
    (safe : 0x199b4 ≤ base v ∨ v 2 ≤ 0x198f8) :
    Table domain start (Base.saved v m) := by
  refine ⟨h.mapped, fun i => (read_same _ _ ?_).trans (h.words i), h.small⟩
  unfold slot
  exact fun j lo hi => r.unchanged j (by omega)

private theorem Entry.indirect (code : Entry (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+7) w a)
    (table : Table domain start a) (i : Fin 47) (index : w 11 = i.val) :
    Link.AtPC text domain s (fuel+7) (start + target i)
      (jumped rv w (address (start + target i))) a := by
  have addr : ∀ j : Fin 47,
      rv.plus (rv.plus (rv.plus 0x1a000 (2^64-1800)) (rv.left j.val 2)) 0 = slot j := by
    decide +kernel
  apply hit.then_segment image (by decide)
  rw [code.jump, index, addr]
  refine Link.Reaches.load (fun j lo hi => table.mapped j ?_ ?_) (table.words i) ?_
  · unfold slot at lo; omega
  · unfold slot at hi; omega
  have go : jumped rv w (address (start + target i)) 13 = address (start + target i) :=
    if_pos (table.small i)
  dsimp only
  rw [go, target_aligned (by have := table.small i; omega) (by unfold address origin; omega),
    dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem Entry.run (code : Entry (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start v m)
    (r : Resources domain v p len pc) (arg : v 11 = kind.toNat)
    (table : Table domain start (saved v m)) :
    ∃ cost t, Active v m t (saved v m) (v 8) ∧ t 10 = v 10 ∧ t 12 = 2 ∧
      (route (scanPolicyFormat kind).toNat = 17 → t 11 = 0) ∧
      Link.AtPC text domain s cost (start + route (scanPolicyFormat kind).toNat)
        t (saved v m) := by
  have first : Link.AtPC text domain s (fuel+7)
      (if 46 < v 11 then start+21 else start+7) (opened v) (saved v m) := by
    have := r.room
    have := r.fits 2
    have sp : rv.plus (v 2) (2^64-32) = base v := by
      change (v 2+(2^64-32)) % 2^64 = v 2-32
      omega
    have mask : rv.mask (v 11) 255 = v 11 := by
      rw [arg]
      exact (show ∀ i : Fin 256, rv.mask i.val 255 = i.val by decide +kernel) kind.toFin
    apply hit.then_segment image (by decide)
    rw [code.enter, sp, mask, show rv.plus 0 46 = 46 by rfl, show rv.plus 0 2 = 2 by rfl]
    apply Link.Reaches.save (size := 32) (by rw [r.top]; omega) (fun x mem => (slots_bound x mem).2)
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Active v m (opened v) (saved v m) (v 8) := by
    refine ⟨⟨rfl, rfl, ?_⟩, fun i away _ => r.unchanged i away, fun _ _ _ => rfl⟩
    intro i q sp _
    have ne : i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 := by simp [volatile] at q; omega
    simp only [opened, put, sp, ne, ↓reduceIte]
  by_cases large : 46 < v 11
  · have outside : route (scanPolicyFormat kind).toNat = 21 := by
      simpa using (show ∀ i : Fin 256, 46 < i.val → route (scanPolicyFormat i.val.toUInt8).toNat = 21
        by decide +kernel) ⟨kind.toNat, kind.toNat_lt⟩ (by rw [arg] at large; exact large)
    rw [if_pos large] at first
    rw [outside]
    exact ⟨_, _, live, rfl, rfl, by simp, first⟩
  rw [if_neg large] at first
  let i : Fin 47 := ⟨kind.toNat, by omega⟩
  have step := code.indirect image first table i arg
  have keep (op : Alu) (dest : Nat) : Active v m (jumped op (opened v) dest) (saved v m) (v 8) := by
    unfold jumped
    iterate 6 refine Active.write ?_ _ _ (by decide)
    exact live
  have dest : target i = route (scanPolicyFormat kind).toNat := by simp [target, i]
  rw [dest] at step
  exact ⟨_, _, keep rv _, rfl, rfl, fun _ => rfl, step⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Policy
