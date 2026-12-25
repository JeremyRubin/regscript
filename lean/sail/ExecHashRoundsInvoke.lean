import ExecHashRoundsFrame
import ExecHashRoundsCode
import Link.ServiceCall

/-! A CHAIN round writes the low byte of its big-endian counter and
  invokes the digest service on the prefix, counter and current node.
  Only the local digest buffer may change during the call. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc helper fuel i table targetPC user : Nat}
  {svc : Link.Services} {parts : List Bytes} {value : Bytes}

private theorem LoopCode.request (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+31) w m)
    (active : Active domain v w pc m i) (byte : i ≤ 255) (width : v 17 ≤ 8)
    (bound : v 12 ≤ 62) (machine : Mapped domain 360 (v 10)) (fits : v 10+360 ≤ 2^64)
    (field : readLE m 8 (v 10+8) = table) (mapped : Mapped domain 72 table)
    (room : table+72 ≤ 2^64) (context : readLE (storeLE m 1 (w 25) i) 8 table = user)
    (target : readLE (storeLE m 1 (w 25) i) 8 (table+40) = address targetPC) :
    let a := storeLE m 1 (w 25) i
    ∃ u, Active domain v u pc a i ∧ u 1 = address (helper+41) ∧ u 10 = user ∧
      u 11 = 0 ∧ u 12 = v 11 ∧ u 13 = v 12+2 ∧ u 14 = base v ∧
      Link.AtPC text domain s (fuel+10) targetPC u a := by
  have top := active.stack.top
  have sp := active.stack.fits 2
  have counter := active.counter
  have addr : rv.plus (w 25) 0 = w 25 := Nat.mod_eq_of_lt (by omega)
  let a := storeLE m 1 (w 25) i
  let t := put (put w 10 table) 15 (address targetPC)
  have next : Link.AtPC text domain s (fuel+4) (helper+35) t a := by
    apply hit.then_segment image (by decide)
    rw [code.lookup,active.machine,active.index,addr,
      show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega),
      show rv.byte i = i from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => machine k (by omega) (by omega)) field ?_
    refine Link.Reaches.store rfl ?_
    rw [show rv.plus table 40 = table+40 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => mapped k (by omega) (by omega)) target ?_
    dsimp only
    rw [if_neg (show address targetPC ≠ 0 by unfold address origin; omega)]
    exact Link.Reaches.tail _ _ _ _
  have live : Active domain v t pc a i := by
    unfold t
    iterate 2 refine Active.put ?_ _ _ (by decide)
    exact active.keep (.refl _) (fun k lo hi => store_outside _ _ _ _ _ (by omega))
  have array : rv.plus (t 20) 0 = v 11 := by
    rw [live.spans]
    exact Nat.mod_eq_of_lt (active.stack.fits 11)
  have count : rv.plus (t 23) 0 = v 12+2 := by
    rw [live.count]
    exact Nat.mod_eq_of_lt (by omega)
  have out : rv.plus (t 2) 0 = base v := by
    rw [live.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨digestArgs rv t user helper,?_,rfl,rfl,rfl,array,count,out,?_⟩
  · unfold digestArgs
    iterate 6 refine Active.put ?_ _ _ (by decide)
    exact live
  have word : address targetPC < 2^64 := by
    rw [← target]
    exact read_fits _ _ _
  have align : address targetPC % 4 = 0 := by unfold address origin; omega
  apply next.then_segment (k := 6) image (by decide)
  rw [code.digest,show t 10 = table from rfl,
    show rv.plus table 0 = table from Nat.mod_eq_of_lt (by omega),
    show t 15 = address targetPC from rfl,target_aligned word align]
  refine Link.Reaches.load (fun k lo hi => mapped k lo (by omega)) context ?_
  rw [dispatch_zero]
  exact Link.Reaches.tail _ _ _ _

theorem LoopCode.invoke (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+31) w m)
    (active : Active domain v w pc m i) (byte : i ≤ 255) (width : v 17 ≤ 8)
    (count : v 12 = parts.length) (bound : v 12 ≤ 62)
    (machine : Mapped domain 360 (v 10)) (fits : v 10+360 ≤ 2^64)
    (field : readLE m 8 (v 10+8) = table) (mapped : Mapped domain 72 table)
    (room : table+72 ≤ 2^64) (context : readLE (storeLE m 1 (w 25) i) 8 table = svc.user)
    (target : readLE (storeLE m 1 (w 25) i) 8 (table+40) = address svc.digestPC)
    (input : Link.DigestInput domain (storeLE m 1 (w 25) i) (v 11) (base v)
      (parts ++ [VM.bigEndian i (v 17), value])) :
    let reply := svc.context.sha256 (parts.flatten ++ VM.bigEndian i (v 17) ++ value)
    Link.ThroughServices text domain svc (fun back => ∃ t a, Active domain v t pc a i ∧
      Link.outputRAM (storeLE m 1 (w 25) i) (base v) 32 reply a ∧
      t 10 = (decide (reply.length = 32)).toNat ∧
      Link.AtPC text domain back 1 (if reply.length = 32 then helper+42 else helper+52) t a) s := by
  obtain ⟨u,live,link,ctx,mode,spans,n,out,atCall⟩ :=
    code.request image hit active byte width bound machine fits field mapped room context target
  let xs := parts ++ [VM.bigEndian i (v 17), value]
  let reply := svc.context.sha256 (parts.flatten ++ VM.bigEndian i (v 17) ++ value)
  have flatten : xs.flatten = parts.flatten ++ VM.bigEndian i (v 17) ++ value := by
    simp [xs,List.flatten_append]
  have call := Link.ServiceCall.digest (h := svc) (parts := xs)
    (domain := domain) (m := storeLE m 1 (w 25) i) link ctx mode
    (by simp [xs,n,count]) (by rw [spans,out]; exact input)
  rw [flatten,out] at call
  apply Link.ThroughServices.call atCall call
  intro back t a ready covered held status changes
  have current := live.resume held (a := a) (fun k lo hi => changes.1 k (by omega))
  refine .done ⟨t,a,current,changes,status,?_⟩
  apply image.segment (by decide) ready covered
  rw [code.check,status]
  by_cases ok : reply.length = 32
  · rw [if_pos ok,decide_eq_true ok,if_neg (by decide)]
    exact Link.Reaches.tail _ _ _ _
  rw [if_neg ok,decide_eq_false ok,if_pos (by decide)]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
