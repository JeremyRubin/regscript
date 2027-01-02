import WalkExecUnarySource
import WalkExecUnaryLocal

/-! The physical cursor already points at the next opcode. Policy
receives a separate two-byte reader, sharing the call and return PCs
with the compact signature form. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte fuel policy addr : Nat} {m a : RAM} {b tag sel : UInt8}
  {tail rest : Bytes}

structure Call (domain : Nat → Prop) (v t : Registers) (pc start : Nat)
    (b op sel fmt : UInt8) (h : RAM) : Prop extends Frame domain v pc t h where
  fits : ∀ i, t i < 2^64
  linkPC : t 1 = address (start+595)
  machine : t 10 = v 10
  reader : t 11 = t 2+24
  opCode : t 12 = op.toNat
  dst : t 13 = b.toNat%16
  localInput : OperandReader (t 11) (t 2+16) 2 h [sel,fmt]

def dispatched (w : Registers) (tag : UInt8) :=
  put (put (tableRegs rv w) 12 (kind tag).toNat) 11 (rv.plus (w 2) 24)

theorem ExecCode.install (code : ExecCode (loadLinked text 0) start policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+581) w
      (storeLE a 1 (w 2+16) sel.toNat))
    (room : w 2+112 < 2^64) (rom : KindTable domain a)
    (safe : 0x1bdcc+11 ≤ w 2 ∨ w 2+112 ≤ 0x1bdcc)
    (high : 80 ≤ tag.toNat) (idx : w 10 = tag.toNat/16-5)
    (fmt : rv.byte (w 11) = (format tag).toNat) :
    Link.AtPC text domain s (fuel+7+4) (start+592) (dispatched w tag)
      (localReader a (w 2) sel (format tag)) := by
  obtain ⟨mapped,word⟩ := rom tag high
  have := tag.toNat_lt
  have size (i : Nat) (lt : i ≤ 48) : rv.plus (w 2) i = w 2 + i :=
    Nat.mod_eq_of_lt (by omega)
  have ptr : rv.plus (tableRegs rv w 10) 0 = 0x1bdcc+(tag.toNat/16-5) := by
    simp [tableRegs, put, show rv.plus 0x1c000 (2^64-564) = 0x1bdcc by decide +kernel]
    rw [idx]
    change ((0x1bdcc+(tag.toNat/16-5))%2^64+0)%2^64 = _
    omega
  let z := storeLE (storeLE a 1 (w 2+16) sel.toNat) 1 (w 2+17) (format tag).toNat
  let r := put (tableRegs rv w) 12 (kind tag).toNat
  have next : Link.AtPC text domain s (fuel+7) (start+588) r z := by
    apply hit.then_segment image (by decide)
    rw [code.table, size 17 (by decide), fmt, ptr]
    refine Link.Reaches.store rfl ?_
    refine Link.Reaches.load mapped ?_ (.tail _ _ _ _)
    rw [read_disjoint _ _ _ _ _ _ (by omega),read_disjoint _ _ _ _ _ _ (by omega)]
    exact word
  apply next.then_segment image (by decide)
  rw [code.reader, show r 2 = w 2 from rfl, show r 11 = w 2+16 from size 16 (by decide),
    show r 15 = 2 from rfl, size 24 (by decide), size 32 (by decide), size 40 (by decide)]
  unfold dispatched
  rw [size 24 (by decide)]
  exact Link.Reaches.store rfl (.store rfl (.store rfl (.tail _ _ _ _)))

theorem Linked.invoke (code : Linked text bytes addr start byte policy)
    (hit : Link.AtPC text domain s fuel (start+574) w a)
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (rom : KindTable domain a) (safe : 0x1bdcc+11 ≤ w 2 ∨ w 2+112 ≤ 0x1bdcc)
    (input : OperandReader (v 12) p len a rest) (same : Outside v a m)
    (high : 80 ≤ tag.toNat) (row : w 9 = tag.toNat) (field : w 11 = sel.toNat)
    (dst : w 13 = lo b) (machine : w 19 = v 10) :
    ∃ n t z, Link.AtPC text domain s n policy t z ∧
      Call domain v t pc start b (kind tag) sel (format tag) z ∧
      OperandReader (v 12) p len z rest ∧ Outside v z m := by
  have := live.top
  have := live.room
  have := h.reader
  have := h.bytes
  have := h.room
  have image := code.leaf.toImage
  obtain ⟨_,first⟩ := code.dispatch.selectRow image hit (by omega) field
  let f := adjusted (rowRegs rv w)
  obtain ⟨idx,fmt,ptr,out,sp⟩ := adjusted.fields row high
  rw [← sp] at first safe
  have end_ := code.dispatch.install image first (by omega) rom safe high idx fmt
  have setup := end_.then_tail image (by decide) (code.short.setup rv _)
  have call := setup.then_tail image (by decide) (Replay.direct_call code.short.call _)
  let t := put (put (dispatched f tag) 10 (rv.plus (dispatched f tag 19) 0)) 1 (address (start+595))
  let z := localReader a (f 2) sel (format tag)
  have spf : f 2 = w 2 := sp
  have saved : Frame domain v pc t z := by
    unfold t dispatched tableRegs
    iterate 9 refine Frame.write ?_ _ _ (by decide)
    exact (adjusted.frame live).keep (fun _ _ _ => rfl)
      (fun _ lo _ => localReader.keep (by omega))
  have top : f 2+112 < 2^64 := by rw [show f 2 = w 2 from sp]; omega
  have reader : t 11 = t 2+24 := by
    simp [t,dispatched,tableRegs,put]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_,t,z,call,⟨saved,?_,rfl,?_,reader,by simp [t,dispatched,put],?_,?_⟩,?_,?_⟩
  · obtain ⟨_, _, ready, _⟩ := call
    exact saved.nested_fits h.fits (.refl _) ready
  · simp [t,dispatched,tableRegs,put]
    rw [show f 19 = v 10 from ptr.trans machine]
    exact Nat.mod_eq_of_lt (h.fits 10)
  · simp [t,dispatched,tableRegs,put]
    exact out.trans (dst.trans (Extended.lo_eq _))
  · rw [reader,show t 2 = f 2 by simp [t,dispatched,tableRegs,put]]
    exact localReader.input top
  · exact input.keep (fun i access => localReader.keep (by omega))
  exact fun i stack pos => (localReader.keep (by omega)).trans (same i stack pos)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
