import WalkExtendedReader
import WalkExecUnaryCode

/-! A selector supplied after the escape nibble must be at least 15.
The structural pass already established that this byte is present. -/
namespace RegScript.RV64.SailProof.WalkBatch.Unary

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text bytes : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers}
  {pc p len start byte fuel policy addr : Nat} {m a : RAM} {b tag sel : UInt8}
  {tail rest : Bytes}

def Selected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (b tag sel : UInt8) (p len : Nat) (rest : Bytes) (m : RAM) :=
  ∃ n w a, Frame domain v pc w a ∧ Outside v a m ∧
    OperandReader (v 12) p len a rest ∧ w 9 = tag.toNat ∧ w 11 = sel.toNat ∧
    w 13 = lo b ∧ w 19 = v 10 ∧ Link.AtPC text domain s n (start+574) w a

def Rejected (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (m : RAM) :=
  ∃ n w a, Frame domain v pc w a ∧ Outside v a m ∧ w 10 = 0 ∧
    Link.AtPC text domain s n (start+154) w a

private theorem Linked.wide (code : Linked text bytes addr start byte policy)
    (hit : Link.AtPC text domain s fuel (start+460) w a)
    (frame : Frame domain v pc w a) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len a (sel::rest)) (same : Outside v a m)
    (rd : w 12 = v 12) (mode : w 8 = 0) (row : w 9 = tag.toNat)
    (machine : w 10 = v 10) (dst : w 13 = lo b) :
    if 15 ≤ sel then Selected text domain s v pc start b tag sel p len rest m
    else Rejected text domain s v pc start m := by
  have leaf := code.leaf
  have setup := code.scan.prepare rv w
  rw [Replay.direct_call code.scan.call] at setup
  have call := hit.then_tail leaf.toImage (by decide) setup
  let t := put (sourceArgs rv w) 1 (address (start+466))
  have live : Frame domain v pc t a := by
    unfold t sourceArgs
    iterate 5 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have := h.top
  have := h.room
  have := h.fits 2
  have out : rv.plus (w 2) 8 = base v+8 := by
    rw [frame.sp]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨u,abi,held,status,back,data⟩ :=
    live.byte leaf call (next := start+466) rfl reader out (by decide) h input
  have test := code.scan.valid u
  have ok : u 10 = 1 := status
  rw [if_neg (by omega)] at test
  have check := back.then_tail leaf.toImage (by decide) test
  have run : u 8 = 0 := (abi 8 rfl).trans mode
  let z := localByte v len 8 (sel::rest) a
  let r := sourceResult rv u sel.toNat
  have next : Link.AtPC text domain s (fuel+6+12+1+6) (start+473) r z := by
    apply check.then_segment leaf.toImage (by decide)
    rw [code.scan.check,held.sp,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) localByte.value ?_
    dsimp only
    rw [if_neg (by omega)]
    exact Link.Reaches.tail _ _ _ _
  let f := put (put r 12 (rv.plus 0 15)) 13 (rv.plus (u 18) 0)
  have saved : Frame domain v pc f z := by
    unfold f r sourceResult
    iterate 7 refine Frame.write ?_ _ _ (by decide)
    exact held
  have arg : r 11 = sel.toNat := (by decide +kernel :
    ∀ i : Fin 256, rv.mask i.val 255 = i.val) sel.toFin
  have valid := code.dispatch.canonical rv r
  dsimp only at valid
  rw [arg,show put (put r 12 (rv.plus 0 15)) 13 (rv.plus (r 18) 0) 12 = 15 from rfl] at valid
  have away := same.local (bs := sel::rest) h (dst := 8) (by decide)
  have eq : 15 ≤ sel ↔ 15 ≤ sel.toNat := UInt8.le_iff_toNat_le
  split <;> rename_i okSel
  · rw [if_pos (eq.mp okSel)] at valid
    refine ⟨_, f, z, saved, away, data, (abi 9 rfl).trans row, arg, ?_, ?_,
      next.then_tail leaf.toImage (by decide) valid⟩
    · have low : lo b < 16 := by rw [Extended.lo_eq]; omega
      change rv.plus (u 18) 0 = _
      rw [abi 18 rfl, show t 18 = rv.plus (w 13) 0 from rfl, dst]
      exact (by change ((lo b+0)%2^64+0)%2^64 = _; omega)
    change u 19 = _
    rw [abi 19 rfl, show t 19 = rv.plus (w 10) 0 from rfl, machine]
    exact Nat.mod_eq_of_lt (h.fits 10)
  have failSel := mt eq.mpr okSel
  rw [if_neg failSel] at valid
  refine ⟨_,f,z,saved,away,?_,(next.then_tail leaf.toImage (by decide) valid).then_tail
    leaf.toImage (by decide) (code.dispatch.reject rv _)⟩
  change rv.join (u 8) (rv.xor (rv.ltU (rv.mask sel.toNat 255) 15) 1) = 0
  rw [run, show rv.mask sel.toNat 255 = sel.toNat from arg]
  change 0 ||| (sltu sel.toNat 15 ^^^ 1) = 0
  unfold sltu
  rw [if_pos (by omega)]
  rfl

theorem Linked.select (code : Linked text bytes addr start byte policy)
    (ready : Consumed text domain s v pc start b tag p len (tail ++ rest) m)
    (h : Caller domain v pc p len) (execute : v 11 = 0) (upper : 80 ≤ tag.toNat)
    (width : Width tag tail) :
    (Valid tag tail ∧ Selected text domain s v pc start b tag (selector tag tail) p len rest m) ∨
    (¬ Valid tag tail ∧ Rejected text domain s v pc start m) := by
  obtain ⟨_,w,frame,same,input,mode,row,machine,field,rd,dst,ptr,hit⟩ := ready
  rw [offset,if_pos (by omega),if_pos (by omega)] at hit
  have test := code.scan.extended rv w
  dsimp only at test
  rw [field,show put w 15 (rv.plus 0 15) 15 = 15 from rfl] at test
  let t := put w 15 (rv.plus 0 15)
  have live := frame.write 15 (rv.plus 0 15) (by decide)
  have low : lo tag = (tag % 16).toNat := Extended.lo_eq _
  unfold Width at width
  by_cases escape : tag % 16 = 15
  · rw [if_neg (fun ne => ne (low.trans (congrArg UInt8.toNat escape)))] at test
    rw [if_pos escape] at width
    obtain ⟨sel,rfl⟩ := List.length_eq_one_iff.mp width
    have gate := code.wide (hit.then_tail code.leaf.toImage (by decide) test)
      live h (sel := sel) (rest := rest) input same rd (mode.trans execute) row machine dst
    simp only [Valid, selector, escape, if_true, List.headD_cons, true_implies]
    split at gate <;> first | exact .inl ⟨by assumption, gate⟩ | exact .inr ⟨by assumption, gate⟩
  have small : lo tag ≠ 15 := fun eq => escape (UInt8.toNat_inj.mp (low.symm.trans eq))
  rw [if_pos small] at test
  rw [if_neg escape] at width
  obtain rfl := List.length_eq_zero_iff.mp width
  have skip := code.scan.direct t
  rw [if_neg (fun ne => ne (show t 8 = 0 from mode.trans execute))] at skip
  rw [selector, if_neg escape]
  exact .inl ⟨fun eq => (escape eq).elim, _, t, _, live, same, input, row, field.trans low,
    dst, ptr, (hit.then_tail code.leaf.toImage (by decide) test).then_tail code.leaf.toImage
      (by decide) skip⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Unary
