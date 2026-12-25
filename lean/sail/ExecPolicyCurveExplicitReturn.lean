import ExecPolicyCurveExplicitCall

/-! A successful reply installs the explicit descriptor. A negative
  reply returns without touching the machine's active curve. -/
namespace RegScript.RV64.SailProof.PolicyOp.Curve

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m a : RAM}
  {text : List Nat} {pc policy take fuel p len table target user : Nat}
  {work : Work} {width : UInt8} {fields rest : Bytes}

def installExplicit (v : Registers) (m : RAM) (width : UInt8) (p len : Nat) : RAM :=
  let z := storeLE m 4 (v 10+328) 4294967295
  let z := storeLE z 4 (v 10+332) width.toNat
  storeLE (storeLE z 8 (v 10+336) p) 8 (v 10+344) len

theorem installExplicit.keep (i : Nat) (gap : i < v 10+328 ∨ v 10+352 ≤ i) :
    installExplicit v m width p len i = m i := by
  unfold installExplicit
  iterate 4 rw [store_outside _ _ _ _ _ (by omega)]

theorem installExplicit.words (v : Registers) (m : RAM) (width : UInt8) {p len : Nat}
    (small : p+len < 2^64) :
    let z := installExplicit v m width p len
    readLE z 4 (v 10+328) = 4294967295 ∧
    readLE z 4 (v 10+332) = width.toNat ∧
    readLE z 8 (v 10+336) = p ∧ readLE z 8 (v 10+344) = len := by
  have := width.toNat_lt
  dsimp only [installExplicit]
  refine ⟨?_,?_,?_,?_⟩
  · iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by omega)
  exact read_store _ _ _ _ (by omega)

theorem installExplicit.view (room : v 10+360 ≤ 2^64) (mapped : Mapped domain 360 (v 10))
    (pos : 1 ≤ width.toNat) (small : width.toNat ≤ 66) (size : fields.length = 6*width.toNat)
    (data : SourceOp.Borrow domain m p (width::fields))
    (apart : p+(fields.length+1) ≤ v 10+328 ∨ v 10+352 ≤ p) :
    Link.Curve domain (installExplicit v m width p (fields.length+1)) (v 10+328)
      (.explicit width.toNat fields) := by
  obtain ⟨id, stored, pointer, count⟩ := words v m width
    (show p+(fields.length+1) < 2^64 by simpa using data.room)
  refine ⟨fun i lo hi => mapped i (by omega) (by omega), by omega, stored,
    pos, small, size, id, count, ?_⟩
  rw [show v 10+328+8 = v 10+336 from rfl, pointer, show width.toNat.toUInt8 = width by simp]
  exact data.keep fun i lo hi => keep i (by rw [List.length_cons] at hi; omega)

theorem ExplicitCode.finish {ok : Bool}
    (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (ready : Ready s w (ptr (policy+463))) (mem : Covers s m domain)
    (frame : Frame domain v w pc m) (machine : w 8 = v 10)
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 10)
    (data : w 9 = p) (size : w 18 = len) (savedWidth : readLE m 1 (base v+560) = width.toNat)
    (status : w 10 = ok.toNat) :
    if ok then Answer text domain s v pc (installExplicit v m width p len) true
    else Answer text domain s v pc m false := by
  have branch : Link.AtPC text domain s 1
      (if w 10 = 0 then policy+988 else policy+464) w m := by
    apply image.segment (by decide) ready mem
    rw [code.answer]
    split <;> exact Link.Reaches.tail _ _ _ _
  cases ok
  · change w 10 = 0 at status
    rw [if_pos status] at branch
    exact frame.answer layout image branch status
  change w 10 = 1 at status
  rw [status, if_neg (by decide)] at branch
  have := frame.stack.top
  have := frame.stack.fits 2
  have held : Frame domain v w pc (installExplicit v m width p len) :=
    frame.keep (.refl _) (fun i _ hi => installExplicit.keep i (by omega))
  let t := put (put (put w 10 width.toNat) 11 (rv.plus 0 (2^64-1))) 10 1
  have out : Frame domain v t pc (installExplicit v m width p len) := by
    unfold t
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact held
  refine out.answer (fuel := 1+8) layout image ?_ rfl
  apply branch.then_segment image (by decide)
  rw [code.install, frame.sp, machine, data, size,
    show rv.plus (base v) 560 = base v+560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 328 = v 10+328 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 332 = v 10+332 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 336 = v 10+336 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 344 = v 10+344 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega)) savedWidth ?_
  have := width.toNat_lt
  exact Link.Reaches.store rfl (.store (Nat.mod_eq_of_lt (show width.toNat < 2^32 by omega))
    (.store rfl (.store rfl (.tail _ _ _ _))))

theorem ExplicitCode.service {h : Link.Services}
    (code : ExplicitCode (loadLinked text 0) policy take)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel h.domainPC w m) (live : Live domain v w pc m)
    (request : Request w policy h.user p (fields.length+1))
    (pos : 1 ≤ width.toNat) (small : width.toNat ≤ 66) (size : fields.length = 6*width.toNat)
    (data : SourceOp.Borrow domain m p (width::fields))
    (room : v 10+360 ≤ 2^64) (above : v 2 ≤ v 10)
    (savedWidth : readLE m 1 (base v+560) = width.toNat) :
    Link.ThroughServices text domain h (fun back =>
      if h.domain width.toNat fields then
        Answer text domain back v pc (installExplicit v m width p (fields.length+1)) true
      else Answer text domain back v pc m false) s := by
  have call : Link.ServiceCall h domain w m (policy+463) h.domainPC (h.domain width.toNat fields)
      (fun a => a = m) := by
    refine .checkDomain request.link request.context pos small size request.length ?_
    rw [request.data, show width.toNat.toUInt8 = width by simp]
    exact data
  apply Link.ThroughServices.call hit call
  rintro back t a ready covered held status rfl
  have frame : Frame domain v t pc a := by
    refine ⟨live.stack, (held 2 (by decide) rfl).trans live.sp, ?_, live.stored⟩
    intro i quiet sp outside
    exact (held i (by rintro rfl; exact outside (by decide)) quiet).trans (live.fixed i quiet sp outside)
  exact .done (code.finish layout image ready covered frame
    ((held 8 (by decide) rfl).trans live.machine) room above
    ((held 9 (by decide) rfl).trans request.savedData)
    ((held 18 (by decide) rfl).trans request.savedLength) savedWidth status)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Curve
