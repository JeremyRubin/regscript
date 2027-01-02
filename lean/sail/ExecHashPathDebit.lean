import ExecHashPathSetup
import ExecHashPathWords

/-! Store the shared span array, zero the level and unused sibling,
  then enter the optional leaf or depth test with both meter words
  committed. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {text : List Nat} {v w : Registers} {m : RAM} {s : Cpu}
  {pc start fuel index width size pre preLen node sibling : Nat}
  {mode : UInt8} {work paid : Work}

private theorem PathStartCode.vectors (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+438) w m)
    (args : PathPrepared domain v w pc m index width size mode paid)
    (ptr : w 15 = pre) (length : w 16 = preLen) (counter : w 17 = base v+96)
    (wide : w 22 = width) (seed : w 14 = node) (len : w 5 = size) :
    let a := pathVectors v m pre preLen node width size
    PathPrepared domain v w pc a index width size mode paid ∧
      Link.AtPC text domain s (fuel+8) (start+446) w a := by
  have := args.stack.top
  have := args.stack.fits 2
  have addr (i : Nat) (small : i ≤ 256) : rv.plus (w 2) i = base v + i := by
    rw [args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨{args with toFrame := args.toFrame.keep (.refl _) (fun j lo hi =>
    pathVectors.keep (by omega))}, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.descriptors, addr 200 (by decide), addr 208 (by decide), addr 216 (by decide),
    addr 224 (by decide), addr 232 (by decide), addr 240 (by decide), addr 248 (by decide),
    addr 256 (by decide), ptr, length, counter, wide, args.buffer, seed, len]
  iterate 8 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

private theorem leafFlag (mode : UInt8) :
    rv.signedKey (srai (rv.left mode.toNat 56) 56) < rv.signedKey 0 ↔ mode.toNat/128 ≠ 0 :=
  (show ∀ x : Fin 256, rv.signedKey (srai (rv.left x.val 56) 56) < rv.signedKey 0 ↔
    x.val/128 ≠ 0 by decide +kernel) mode.toFin

private theorem PathStartCode.pay (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+446) w m)
    (args : PathPrepared domain v w pc m index width size mode paid)
    (above : v 2 ≤ v 10) (room : v 10+352 ≤ 2^64) :
    let a := pathDebit v m paid
    ∃ t, PathLive domain v t pc a index width size (mode.toNat%128) ∧
      t 11 = base v+88 ∧ Link.AtPC text domain s (fuel+8)
        (if mode.toNat/128 = 0 then start+454 else start+535) t a := by
  let t := pathFlags rv w
  have := args.stack.top
  have := args.stack.fits 2
  have addr (i : Nat) (small : i ≤ 272) : rv.plus (w 2) i = base v + i := by
    rw [args.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have live : Frame domain v t pc (pathDebit v m paid) := by
    unfold t pathFlags
    iterate 2 refine Frame.put ?_ _ _ (by decide)
    exact args.toFrame.keep (.refl _)
      (fun j lo hi => pathDebit.keep (by omega) (by omega) (by omega))
  refine ⟨t,⟨live,args.machine,args.dst,args.len,args.idx,args.levels,args.high⟩,args.buffer,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.debit, addr 96 (by decide), addr 264 (by decide), addr 272 (by decide), args.machine,
    show rv.plus (v 10) 16 = v 10+16 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl (.store args.spent (.store args.left (.store rfl (.store rfl ?_))))
  have flag : rv.signedKey (pathFlags rv w 10) < rv.signedKey 0 ↔ mode.toNat/128 ≠ 0 := by
    change rv.signedKey (srai (rv.left (w 10) 56) 56) < rv.signedKey 0 ↔ _
    rw [args.flags]
    exact leafFlag mode
  by_cases leaf : mode.toNat/128 = 0
  · rw [if_neg (fun h => flag.mp h leaf), if_pos leaf]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos (flag.mpr leaf), if_neg leaf]
  exact Link.Reaches.tail _ _ _ _

theorem PathStartCode.enter (code : PathStartCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+429) w
      (pathCounts v m (mode.toNat/128) (mode.toNat%128) (preLen+2*width+2*size)))
    (args : PathPriced domain v w pc m index width size mode (preLen+2*width+2*size) work)
    (data : PolicyOp.VerifyMachine domain v m work)
    (ptr : readLE m 8 (base v+1224) = pre) (length : readLE m 8 (base v+1232) = preLen)
    (seed : readLE m 8 (base v+128) = node) (len : readLE m 8 (base v+136) = size)
    (rest : readLE m 8 (base v+112) = sibling) (wide : width ≤ 8)
    (room : preLen+2*width+2*size ≤ 1024)
    (funded : Compute.path (preLen+2*width+2*size) (mode.toNat%128) (mode.toNat/128) ≤
      work.remaining.toNat) :
    let depth := mode.toNat%128
    let leaf := mode.toNat/128
    let paid := bodyCost work (Compute.path (preLen+2*width+2*size) depth leaf)
    let a := pathInitial v m paid pre preLen node width size depth leaf
    PathHeader v a pre preLen node sibling width size depth leaf ∧
      ∃ t, PathLive domain v t pc a index width size depth ∧ t 11 = base v+88 ∧
        Link.AtPC text domain s (fuel+9+8+8)
          (if leaf = 0 then start+454 else start+535) t a := by
  obtain ⟨_, prepared, p, n, counter, widthEq, q, sizeEq, step⟩ :=
    code.prepare image hit args data ptr length seed len funded
  obtain ⟨live, next⟩ := code.vectors image step prepared p n counter widthEq q sizeEq
  have := mode.toNat_lt
  exact ⟨pathInitial.header args.stack _ data.above ptr length seed len rest wide
    (by omega) (by omega) room, code.pay image next live data.above data.room⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
