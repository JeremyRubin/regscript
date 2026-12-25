import ExecHashPathRequest
import ExecHashPathDigest
import ExecHashPathLevels

/-! One PATH level consumes a sibling and hashes both children in
  index order. Only a successful digest advances the level. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}
  {svc : Link.Services} {pre node siblings reply : Bytes} {p q sib table : Nat}

def PathStep (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (m : RAM) (index width size depth h : Nat) : Option Bytes → Cpu → Prop
  | none, back => ∃ z, PathSaved v z m ∧ PolicyOp.Answer text domain back v pc z false
  | some next, back =>
    ∃ t z, PathCurrent domain v m z width size next ∧
      PathLevel domain v t pc z (index/2) width size depth (h+2) ∧
      SourceOp.Borrow domain z (base v+32) next ∧
      Link.AtPC text domain back 4 (if h+2 ≠ depth+1 then start+426 else start+473) t z

theorem PathLoopCode.step (code : PathLoopCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (addr : PathAddressCode (loadLinked text 0) start)
    (digest : PathDigestCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+426) w a)
    (live : PathLevel domain v w pc a index width size depth (h+1))
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (cur : PathCurrent domain v m a width size node) (inside : h < depth)
    (fits : index < 2^64) :
    Link.ThroughServices text domain svc
      (PathStep text domain v pc start m index width size depth h
        (VM.hashN svc.context size (levelParts pre width h index size node siblings).flatten)) s := by
  obtain ⟨_,t,z,active,saved,counter,input,call⟩ :=
    code.request addr image hit live data cur inside fits
  obtain ⟨field,context,target⟩ := data.request saved
  have run := digest.level.invoke (svc := svc) layout image call active.toFrame active.machine
    active.len data.bound rfl data.machine data.fits field data.slots data.room context target input
  let reply := svc.context.sha256 (levelParts pre width h index size node siblings).flatten
  refine run.bind ?_
  rintro back ⟨b,changed,returned⟩
  have := data.bound
  have := data.limit
  have := data.high
  have stable : PathSaved v b m := by
    intro j x y z w
    exact (changed j (by omega) z).trans (saved j x y z w)
  by_cases len : reply.length = 32
  · rw [if_pos len] at returned
    obtain ⟨_,frame,regs,slot,bytes,ready,covered⟩ := returned
    have restored := active.restore frame regs slot
    obtain ⟨_,next,branch⟩ := code.next image ready covered restored (by omega)
    have counter' : Rounds.Counter b (base v+72) width :=
      counter.keep (fun j lo hi => changed j (by omega) (by omega))
    have pub := PathCurrent.publish data stable counter' len bytes
    have ok : VM.hashN svc.context size (levelParts pre width h index size node siblings).flatten =
        some (reply.take size) := by
      unfold reply at len
      simp only [VM.hashN, guard, beq_iff_eq, if_pos len]
      rfl
    rw [ok]
    exact .done ⟨_, _, pub, next, bytes.keep (fun j lo hi =>
      pathPublish.keep (by rw [List.length_take] at hi; omega)), branch⟩
  rw [if_neg len] at returned
  have failed : VM.hashN svc.context size (levelParts pre width h index size node siblings).flatten =
      none := by
    unfold reply at len
    simp only [VM.hashN, guard, beq_iff_eq, if_neg len]
    rfl
  rw [failed]
  exact .done ⟨_,stable,returned⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
