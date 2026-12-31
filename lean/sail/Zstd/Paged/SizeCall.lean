import Zstd.Paged.SizeVerifier
import ZstdDecodeVerifier
import ZstdPrefix

/-! The linked size query calls read_prefix on a stack-local Input.
    A null body is rejected without requiring mapped input bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {pc fuel : Nat} {body : List Byte}

def sp (v : Registers) := v 2-48

structure SizeInput (domain : Nat → Prop) (v : Registers) (m : RAM) (body : List Byte) : Prop where
  room : 48 ≤ v 2
  stack : Mapped domain 48 (sp v)
  len : v 11 = body.length
  fits : v 10+body.length < 2^64
  apart : v 10 ≠ 0 → v 2 ≤ v 10 ∨ v 10+body.length ≤ sp v
  source : v 10 ≠ 0 → Mapped domain body.length (v 10)
  bytes : v 10 ≠ 0 → ∀ i b, body[i]? = some b → (m (v 10 + i)).toNat = b.toNat
  dst : v 12 ≠ 0 → v 2 ≤ v 12 ∨ v 12+8 ≤ sp v
  endPtr : v 12+8 ≤ 2^64

theorem SizeInput.top (h : SizeInput domain v m body) : sp v+48 = v 2 := Nat.sub_add_cancel h.room

def before (v : Registers) (m : RAM) :=
  let saved := storeLE (storeLE m 8 (sp v+40) (v 1)) 8 (sp v+32) (v 8)
  storeLE (storeLE saved 8 (sp v+16) (v 10)) 8 (sp v+24) (v 11)

def parsed (v : Registers) (m : RAM) (body : List Byte) :=
  applyStores (RVPrefix.events body (sp v+16) (sp v+8) (v 10)) (before v m)

theorem before.outside {i : Nat} (h : SizeInput domain v m body)
    (away : i < sp v+16 ∨ v 2 ≤ i) : before v m i = m i := by
  have := h.top
  simp (disch := omega) only [before,store_outside]

private theorem parseSize (hit : Link.AtPC Verifier.text domain s fuel ZstdPC.readPrefix w (before v m))
    (h : SizeInput domain v m body) (small : v 2 < 2^64)
    (link : w 1 = address (ZstdPC.size+10)) (cursor : w 10 = sp v+16) (out : w 11 = sp v+8) :
    (∀ i, (i < sp v+8 ∨ sp v+32 ≤ i) → parsed v m body i = before v m i) ∧
      ∃ t, Preserved w t ∧ t 10 = prefixResult (v 10) body ∧
        Link.AtPC Verifier.text domain s (fuel+81) (ZstdPC.size+10) t (parsed v m body) := by
  have := h.top
  have := h.fits
  have base : readLE (before v m) 8 (sp v+16) = v 10 := by
    unfold before
    dsimp only
    refine Eq.trans (read_same _ _ fun i lo hi =>
      store_outside _ 8 (sp v+24) (v 11) i (by omega)) (read_store _ _ _ _ (by omega))
  have record : Mapped domain 16 (sp v+16) := fun i lo hi => h.stack i (by omega) (by omega)
  by_cases null : v 10 = 0
  · have proof := RVPrefix.call_read_prefix w body (ptr := sp v+16) (tape := sp v+8)
      (by omega) (by omega) h.fits
    rw [call,put_same cursor,put_same out,RVPrefix.events.eq_def,if_pos null] at proof
    unfold parsed
    rw [RVPrefix.events.eq_def,if_pos null]
    obtain ⟨cpu,steps,entry,ram⟩ := hit
    have ok : consistent [.read 8 (sp v+16) (v 10)] (before v m) := ⟨base,trivial⟩
    obtain ⟨t,kept,val,last,more,done⟩ := zstd_prefix.invoke entry ram link proof ok
      (by intro n addr value mem; simp only [List.mem_singleton,Event.read.injEq] at mem
          obtain ⟨rfl,rfl,_⟩ := mem
          exact fun i lo hi => record i lo (by omega))
    exact ⟨fun _ _ => rfl,t,kept,val,last,steps.append more,done⟩
  have := h.apart null
  have len : readLE (before v m) 8 (sp v+16+8) = body.length :=
    (read_store _ _ _ _ (by have := h.len; omega)).trans h.len
  have backing : ∀ i b, body[i]? = some b → (before v m (v 10 + i)).toNat = b.toNat := by
    intro i b mem
    have := (List.getElem?_eq_some_iff.mp mem).choose
    rw [before.outside h (by omega),h.bytes null i b mem]
  obtain ⟨same,result⟩ := runPrefix zstd_prefix hit link cursor out (by omega) (by omega)
    h.fits (by omega) (by omega) (by omega) record (h.source null) base len backing
  exact ⟨fun i away => same i (by omega) (by omega),result⟩

theorem sizeCall (entry : Ready s v (ptr ZstdPC.size)) (ram : Covers s m domain)
    (h : SizeInput domain v m body) :
    (∀ i, (i < sp v+8 ∨ sp v+32 ≤ i) → parsed v m body i = before v m i) ∧
      ∃ t, Untouched v t ∧ t 2 = sp v ∧ t 8 = v 12 ∧ t 10 = prefixResult (v 10) body ∧
        Link.AtPC Verifier.text domain s 91 (ZstdPC.size+10) t (parsed v m body) := by
  have code : SizeCode (loadLinked Verifier.text 0) ZstdPC.size ZstdPC.readPrefix := zstd_size
  obtain ⟨word,eq,_⟩ := entry.gprs 1
  change word.toNat = v 2 at eq
  have small : v 2 < 2^64 := eq ▸ word.isLt
  have := h.top
  have := h.endPtr
  have move : rv.plus (v 2) (2^64-48) = sp v := by
    change (v 2+(2^64-48)) % 2^64 = _
    omega
  let w := sizeArgs rv v (sp v)
  have enter : Link.AtPC Verifier.text domain s 8 (ZstdPC.size+8) w (before v m) := by
    apply verifier_image.segment (dest := address (ZstdPC.size+8)) (v := w)
      (after := before v m) (by decide) entry ram
    rw [code.enter,move]
    dsimp only
    rw [show rv.plus (sp v) 16 = sp v+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (sp v) 24 = sp v+24 from Nat.mod_eq_of_lt (by omega)]
    apply Link.Reaches.save (size := 48) (by omega) (by decide)
    exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
  have hit := enter.then_tail verifier_image (by decide) (Replay.direct_call code.call _)
  obtain ⟨same,t,keep,value,done⟩ := parseSize hit h small rfl
    (Nat.mod_eq_of_lt (show sp v+16 < 2^64 by omega)) (Nat.mod_eq_of_lt (show sp v+8 < 2^64 by omega))
  refine ⟨same,t,?_,keep 2 rfl,(keep 8 rfl).trans (Nat.mod_eq_of_lt (show v 12+0 < 2^64 by omega)),
    value,done⟩
  apply Untouched.call _ keep
  unfold w sizeArgs
  repeat first | exact .refl _ | refine Untouched.update ?_ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
