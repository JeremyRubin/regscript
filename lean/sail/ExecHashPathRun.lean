import ExecHashPathStep

/-! For a positive depth the result always resides in the local node
  buffer. Induct over the unprocessed sibling count. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}
  {svc : Link.Services} {pre node siblings reply : Bytes} {p q sib table : Nat}

def PathRoot (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc start : Nat)
    (m : RAM) (size depth : Nat) : Option Bytes → Cpu → Prop
  | none, back => ∃ a, PathSaved v a m ∧ PolicyOp.Answer text domain back v pc a false
  | some xs, back =>
    ∃ a u, PathSaved v a m ∧ Frame domain v u pc a ∧ u 9 = v 10 ∧ u 8 = v 13 ∧
      u 20 = depth ∧ u 12 = base v+48 ∧ u 13 = size ∧ u 18 = size ∧ xs.length = size ∧
      SourceOp.Borrow domain a (base v+48) xs ∧ Link.AtPC text domain back 7 (start+452) u a

private theorem pathRows.step (ctx : VM.Context) (pre node siblings : Bytes)
    (width size h index n : Nat) :
    pathRows ctx pre width size h index (n+1) node (siblings.drop (h*size)) =
      (VM.hashN ctx size (levelParts pre width h index size node siblings).flatten).bind
        fun next => pathRows ctx pre width size (h+1) (index/2) n next
          (siblings.drop ((h+1)*size)) := by
  rw [pathRows, Nat.succ_mul, List.drop_drop]
  rfl

private theorem PathLoopCode.last (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s 4 (start+422) w a)
    (live : PathLevel domain v w pc a index width size depth h)
    (cur : PathCurrent domain v m a width size node)
    (out : SourceOp.Borrow domain a (base v+48) node) :
    PathRoot text domain v pc start m size depth (some node) s := by
  have := live.stack.top
  have := live.stack.fits 2
  have step := hit.then_tail image (by decide) (code.finish rv w)
  rw [live.sp, show rv.plus (base v) 48 = base v+48 from Nat.mod_eq_of_lt (by omega)] at step
  have := out.room
  have := cur.len
  have sizeEq : rv.plus (w 18) 0 = size := by
    rw [live.len]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨a,_,cur.saved,(live.toFrame.put 12 _ (by decide)).put 13 _ (by decide),
    live.machine,live.dst,live.levels,rfl,sizeEq,live.len,cur.len,out,step⟩

theorem PathLoopCode.run (code : PathLoopCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (addr : PathAddressCode (loadLinked text 0) start)
    (digest : PathDigestCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+376) w a)
    (live : PathLevel domain v w pc a index width size depth (h+1))
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (cur : PathCurrent domain v m a width size node) (fits : index < 2^64)
    (n : Nat) (total : h+(n+1) = depth) :
    Link.ThroughServices text domain svc (PathRoot text domain v pc start m size depth
      (pathRows svc.context pre width size h index (n+1) node (siblings.drop (h*size)))) s := by
  induction n generalizing s w a fuel index h node with
  | _ =>
    rw [pathRows.step]
    have step := code.step layout addr digest image hit live data cur (by omega) fits
    refine step.bind ?_
    intro back result
    cases reply : VM.hashN svc.context size
        (levelParts pre width h index size node siblings).flatten with
    | none =>
      rw [reply] at result
      exact .done result
    | some next =>
      rw [reply] at result
      rw [Option.bind_some]
      obtain ⟨_, _, state, frame, out, branch⟩ := result
      first
      | rw [if_neg (by omega)] at branch
        rw [pathRows]
        exact .done (code.last image branch frame state out)
      | rw [if_pos (by omega)] at branch
        apply_assumption <;> first | exact branch | exact frame | exact state | omega

theorem PathLoopCode.levels (code : PathLoopCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start)
    (addr : PathAddressCode (loadLinked text 0) start)
    (digest : PathDigestCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+367) w a)
    (live : PathLive domain v w pc a index width size depth)
    (data : PathData domain svc v pc table m pre siblings p sib width size depth)
    (cur : PathCurrent domain v m a width size node) (fits : index < 2^64)
    (positive : 0 < depth) :
    Link.ThroughServices text domain svc (PathRoot text domain v pc start m size depth
      (pathRows svc.context pre width size 0 index depth node siblings)) s := by
  obtain ⟨_,frame,step⟩ := code.beginLoop image hit live data.aligned data.high data.limit
  have run := code.run (h := 0) layout addr digest image step frame data cur fits
    (depth-1) (by omega)
  rw [Nat.zero_mul, List.drop_zero, Nat.sub_add_cancel positive] at run
  exact run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
