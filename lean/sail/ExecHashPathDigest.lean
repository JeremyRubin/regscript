import ExecHashPathCopy

/-! The leaf and level paths call the same service. A malformed
  digest exits immediately. A valid digest is copied to the current node. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc start site fuel table size : Nat} {leaf : Bool}
  {svc : Link.Services} {parts : List Bytes} {reply : Bytes}

private theorem requestKept (op : Alu) (w : Registers) (table target user site : Nat)
    (leaf : Bool) :
    Restores w (pathRequest op (put (put w 10 table) 15 target) user site leaf) := by
  intro i link quiet
  have a : i ≠ 10 := by rintro rfl; contradiction
  have b : i ≠ 11 := by rintro rfl; contradiction
  have c : i ≠ 12 := by rintro rfl; contradiction
  have d : i ≠ 13 := by rintro rfl; contradiction
  have e : i ≠ 14 := by rintro rfl; contradiction
  have f : i ≠ 15 := by rintro rfl; contradiction
  simp only [pathRequest,put,if_neg link,if_neg a,if_neg b,if_neg c,if_neg d,if_neg e,if_neg f]

private theorem PathDigestArm.request (code : PathDigestArm (loadLinked text 0) start site leaf)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel site w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10)
    (count : parts.length = if leaf then 4 else 5)
    (mapped : Mapped domain 360 (v 10)) (fits : v 10+360 ≤ 2^64)
    (field : readLE m 8 (v 10+8) = table) (slots : Mapped domain 72 table)
    (room : table+72 ≤ 2^64) (context : readLE m 8 table = svc.user)
    (target : readLE m 8 (table+40) = address svc.digestPC)
    (input : Link.DigestInput domain m (base v+168) (base v+136) parts) :
    let reply := svc.context.sha256 parts.flatten
    ∃ u, Restores w u ∧ Link.AtPC text domain s (fuel+9) svc.digestPC u m ∧
      Link.ServiceCall svc domain u m (site+9) svc.digestPC (decide (reply.length = 32))
        (Link.outputRAM m (base v+136) 32 reply) := by
  let t := put (put w 10 table) 15 (address svc.digestPC)
  have enter : Link.AtPC text domain s (fuel+3) (site+3) t m := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,machine,show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) field ?_
    rw [show rv.plus table 40 = table+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => slots i (by omega) (by omega)) target ?_
    dsimp only
    rw [if_neg (show address svc.digestPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  have word : address svc.digestPC < 2^64 := by
    rw [← target]
    exact read_fits _ _ _
  have align : address svc.digestPC % 4 = 0 := by unfold address origin; omega
  let u := pathRequest rv t svc.user site leaf
  have call : Link.AtPC text domain s (fuel+9) svc.digestPC u m := by
    apply enter.then_segment (k := 6) image (by decide)
    rw [code.digest,show t 10 = table from rfl,
      show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
      show t 15 = address svc.digestPC from rfl,target_aligned word align]
    refine Link.Reaches.load (fun i lo hi => slots i lo (by omega)) context ?_
    rw [dispatch_zero]
    exact Link.Reaches.tail _ _ _ _
  have := frame.stack.top
  have := frame.stack.fits 2
  have array : u 12 = base v+168 := by
    change rv.plus (w 2) 168 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have output : u 14 = base v+136 := by
    change rv.plus (w 2) 136 = _
    rw [frame.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have n : u 13 = parts.length := by
    rw [count]
    unfold u
    cases leaf <;> rfl
  have request := Link.ServiceCall.digest (h := svc) (domain := domain) (m := m)
    (pc := site+9) (w := u) (parts := parts) rfl rfl rfl n (by rw [array,output]; exact input)
  rw [output] at request
  exact ⟨u,requestKept _ _ _ _ _ _ _,call,request⟩

theorem PathDigestArm.invoke (code : PathDigestArm (loadLinked text 0) start site leaf)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m)
    (frame : Frame domain v w pc m) (machine : w 9 = v 10)
    (width : w 18 = size) (bound : size ≤ 32)
    (count : parts.length = if leaf then 4 else 5)
    (mapped : Mapped domain 360 (v 10)) (fits : v 10+360 ≤ 2^64)
    (field : readLE m 8 (v 10+8) = table) (slots : Mapped domain 72 table)
    (room : table+72 ≤ 2^64) (context : readLE m 8 table = svc.user)
    (target : readLE m 8 (table+40) = address svc.digestPC)
    (input : Link.DigestInput domain m (base v+168) (base v+136) parts) :
    let reply := svc.context.sha256 parts.flatten
    Link.ThroughServices text domain svc (fun back =>
      ∃ a : RAM, (∀ i, (i < base v+32 ∨ base v+32+size ≤ i) →
        (i < base v+136 ∨ base v+168 ≤ i) → a i = m i) ∧
        if reply.length = 32 then
          ∃ t, Frame domain v t pc a ∧
            (∀ i, i ≠ 1 → i ≠ 22 → volatile i = false → t i = w i) ∧
            t 22 = (if leaf then base v+32 else w 22) ∧
            SourceOp.Borrow domain a (base v+32) (reply.take size) ∧
            Ready back t (ptr (site+10+(if leaf then 4 else 3)+2)) ∧ Covers back a domain
        else PolicyOp.Answer text domain back v pc a false) s := by
  obtain ⟨u,regs,atCall,call⟩ :=
    code.request image hit frame machine count mapped fits field slots room context target input
  let reply := svc.context.sha256 parts.flatten
  apply Link.ThroughServices.call atCall call
  intro back t a ready covered held status changes
  have keep : Restores w t := fun i ne quiet => (held i ne quiet).trans (regs i ne quiet)
  have live := frame.resume keep (a := a) (fun i lo hi => changes.1 i (by omega))
  have check : Link.AtPC text domain back 1
      (if reply.length = 32 then site+10 else start+354) t a := by
    apply image.segment (by decide) ready covered
    rw [code.check,status]
    by_cases ok : reply.length = 32
    · rw [if_pos ok,decide_eq_true ok,if_neg (by decide)]
      exact Link.Reaches.tail _ _ _ _
    rw [if_neg ok,decide_eq_false ok,if_pos (by decide)]
    exact Link.Reaches.tail _ _ _ _
  by_cases ok : reply.length = 32
  case neg =>
    rw [if_neg ok] at check
    refine .done ⟨a,fun i _ away => changes.1 i away,?_⟩
    rw [if_neg ok]
    exact live.answer layout image check (by rw [status,decide_eq_false ok])
  rw [if_pos ok] at check
  have := frame.stack.top
  have := frame.stack.fits 2
  have src := changes.borrow (by omega) input.output ok
  have copy := code.copyStep image check live ((keep 18 (by decide) rfl).trans width) bound src ok
  apply Link.ThroughMemory.services
  apply copy.map
  intro next result
  obtain ⟨r,current,fixed,pointer,node,state⟩ := result
  refine ⟨Link.moveBytes a (base v+32) (base v+136) size,?_,?_⟩
  · intro i dest out
    rw [Link.moveBytes,if_neg (by omega)]
    exact changes.1 i out
  rw [if_pos ok]
  refine ⟨r,current,fun i ne other quiet => (fixed i ne other quiet).trans (keep i ne quiet),
    ?_,node,state⟩
  rw [pointer,keep 22 (by decide) rfl]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
