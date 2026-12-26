import ExecHashChainFeeCode

/-! A null chain slot selects the internal loop. The external ABI passes
  the output pointer on the stack. The helper receives it in t3. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def chainExternal (op : Alu) (w : Registers) (user seed start : Nat) :=
  let t := put (put w 10 user) 13 seed
  let t := put (put t 14 (op.plus (w 2) 152)) 11 (op.plus (w 2) 184)
  put (put (put t 14 (op.plus (w 18) 0)) 15 (op.plus (w 19) 0)) 1 (address (start+314))

def chainInternal (op : Alu) (w : Registers) (seed : Nat) :=
  let t := put (put w 13 seed) 11 (op.plus (w 2) 184)
  let t := put (put t 28 (op.plus (w 2) 152)) 10 (op.plus (w 9) 0)
  put (put t 14 (op.plus (w 18) 0)) 15 (op.plus (w 19) 0)

structure ChainDispatch (code : List Insn) (start helper : Nat) : Prop where
  select : ∀ op w, runSegment code op 3 (start+303) w =
    .read 8 (op.plus (w 9) 8) fun table =>
    .read 8 (op.plus table 48) fun target =>
      let t := put (put w 10 table) 6 target
      if target = 0 then .tail (address (start+316)) t else .tail (address (start+306)) t
  external : ∀ op w, runSegment code op 8 (start+306) w =
    .read 8 (op.plus (w 10) 0) fun user =>
    .read 8 (op.plus (w 2) 48) fun seed =>
    .write 8 (op.plus (w 2) 0) (op.plus (w 2) 152) <|
      dispatch code.length (jalrTarget (w 6) 0) (chainExternal op w user seed start)
        (runSegment code op 0)
  internal : ∀ op w, runSegment code op 6 (start+316) w =
    .read 8 (op.plus (w 2) 48) fun seed =>
      .tail (address (start+322)) (chainInternal op w seed)
  call : Replay.callTarget code (start+322) = some (address helper)

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers} {s : Cpu} {m a : RAM}
  {pc start fuel table user ptr n first stop width size total helper target : Nat}

structure ChainRequest (domain : Nat → Prop) (v t : Registers) (pc : Nat) (m : RAM)
    (ret ptr n first stop width size total : Nat) : Prop extends Frame domain v t pc m where
  link : t 1 = address ret
  machine : t 9 = v 10
  dst : t 8 = v 13
  outputSize : t 18 = size
  rounds : t 20 = stop-first
  blocks : t 21 = VM.blocks total
  spans : t 11 = base v+184
  count : t 12 = n
  seed : t 13 = ptr
  len : t 14 = size
  beginAt : t 15 = first
  endAt : t 16 = stop
  counter : t 17 = width

theorem ChainDispatch.choose (code : ChainDispatch (loadLinked text 0) start helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+303) w m)
    (args : ChainArgs domain v w pc m n first stop width size total)
    (machine : Mapped domain 352 (v 10)) (fits : v 10+352 ≤ 2^64)
    (field : readLE m 8 (v 10+8) = table)
    (mapped : Mapped domain 72 table) (room : table+72 ≤ 2^64)
    (slot : readLE m 8 (table+48) = target) :
    ∃ t, ChainArgs domain v t pc m n first stop width size total ∧
      t 10 = table ∧ t 6 = target ∧ Link.AtPC text domain s (fuel+3)
        (if target = 0 then start+316 else start+306) t m := by
  let t := put (put w 10 table) 6 target
  refine ⟨t, ⟨(args.toFrame.put 10 _ (by decide)).put 6 _ (by decide), args.machine,
    args.dst, args.width, args.size, args.first, args.stop, args.rounds, args.blocks,
    args.count⟩, rfl, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.select, args.machine, show rv.plus (v 10) 8 = v 10+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => machine i (by omega) (by omega)) field ?_
  rw [show rv.plus table 48 = table+48 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) slot ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
