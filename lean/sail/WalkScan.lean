import WalkFrame

/-! Scan one packed call instruction from walk_step entry through
the return to its caller, using the linked jump table. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Layout (text : List Nat) (start : Nat) (l : Site) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  dispatch : Dispatch (loadLinked text 0) start
  branch : Branch (loadLinked text 0) start l
  headers : Batch.HeaderScan text l
  pop : Link.Epilogue (loadLinked text 0) (start+161) 80 slots

variable {domain : Nat → Prop} {v : Registers} {pc d p len table origin start loops : Nat}
  {text : List Nat} {l : Site} {s : Cpu} {m : RAM} {b : UInt8} {bs : List UInt8}
  {memory : ReleaseControl.Bytes} {r : CSource.Reader}
  {dir : ReleaseControl.Directory} {current : Option Nat}

theorem Layout.route (code : Layout text start l) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (pool : d ≠ 0) (scan : v 11 = 1)
    (kind : b = 0x5c ∨ b = 0x5d ∨ b = 0x5e)
    (jump : Jump domain start (consumed v len b bs m) 3)
    (bindings : Batch.Bindings domain (nested start v p len d b bs) d
      dir.cursorBanks.length (consumed v len b bs m)) :
    Link.AtPC text domain s 37 (start+357) (atRange start v p len d b bs)
      (consumed v len b bs m) := by
  have top := code.push.enter code.image entry ram h input
  have field := bindings.pool.mapped
  have bound := bindings.pool.fits
  have pointer := bindings.pointer
  rw [h.args.1] at field bound pointer
  have read := code.push.readHeader code.image top h input bound field pointer
  rw [if_neg pool] at read
  have loaded := code.push.mode code.image read
  have mode : fetched v p len d b bs 11 = 1 := scan
  rw [if_pos (show fetched v p len d b bs 11 ≠ 0 by rw [mode]; decide)] at loaded
  have group : fetched v p len d b bs 14 = 5 := by
    have value (op : Alu) (w : Registers) (x y z : Nat) :
        splitHeader op w p x y b.toNat z 14 = op.right b.toNat 4 := rfl
    unfold fetched
    rw [value]
    rcases kind with rfl | rfl | rfl <;> decide
  exact code.dispatch.route code.image loaded pool group rfl kind jump

def Returned (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v : Registers) (pc p len : Nat) (frame : Option ReleaseControl.Frame) (m : RAM) : Prop :=
  ∃ cost t a, Preserved v t ∧ t 10 = stepStatus (Batch.frameStatus frame) ∧
    Link.AtPC text domain s cost pc t a ∧ Outside v a m ∧
    ∀ rest, Batch.frameTail frame = some rest → OperandReader (v 12) p len a rest

private theorem Layout.fromRange {w : Registers} (code : Layout text start l)
    (h : Caller domain v pc p r.len) (live : r.Live memory (2^64-1))
    (wire : r.unread memory = b::bs) (input : OperandReader (v 12) p r.len m (b::bs))
    (hit : Link.AtPC text domain s 37 (start+357) w (consumed v r.len b bs m))
    (frame : Frame domain v pc w (consumed v r.len b bs m))
    (sp : callee start w 2 = base v) (reader : callee start w 11 = v 12)
    (arg : w 15 = b.toNat) (scan : w 11 = 1) (kind : b = 0x5c ∨ b = 0x5d ∨ b = 0x5e)
    (restore : b = 0x5e →
      Batch.GuardReads domain (callee start w) (consumed v r.len b bs m) d ∧
      (current = none → Batch.callCount (consumed v r.len b bs m) d = 0))
    (loaded : Batch.Loaded domain (callee start w) (consumed v r.len b bs m)
      d p table origin dir current)
    (bindings : Batch.Bindings domain (callee start w)
      d dir.cursorBanks.length (consumed v r.len b bs m)) :
    Returned text domain s v pc p r.len (ReleaseControl.frame dir current loops b bs) m := by
  obtain ⟨_, _, ready, _⟩ := code.branch.call code.image hit arg kind
  have call := h.call (addr := start+367) sp rfl (frame.nested_fits h.fits
    (callee_kept w start) ready) bindings
  have after := CSource.Reader.skip_live live (n := 1) (by
    rw [← CSource.Reader.unread_length live, wire]; simp)
  have rest : (r.skip 1).unread memory = bs := by rw [CSource.Reader.unread_skip, wire]; rfl
  have data : Batch.Operands domain (callee start w) d p (r.skip 1).len (consumed v r.len b bs m)
      ((r.skip 1).unread memory) := by
    rw [rest]
    exact h.input input sp reader loaded.count.field.stack
  have result := code.branch.through (loops := loops) code.image code.headers code.pop hit
    frame (h.apart sp reader) arg scan kind call after data restore loaded bindings
  rw [rest] at result
  obtain ⟨_, u, out, abi, status, finish, outside, suffix⟩ := result
  rw [reader] at suffix
  exact ⟨_, u, out, abi, status, finish, h.outside sp reader outside, suffix⟩

/-- Both the code and the data bytes are fixed by the link. -/
structure Linked (text bytes : List Nat) (base start : Nat) (l : Site) : Prop
    extends Layout text start l where
  jump : ∀ {domain : Nat → Prop} {m : RAM}, Link.Rodata domain base bytes m → Table domain start m

theorem Linked.scan {bytes : List Nat} {data : Nat} (code : Linked text bytes data start l)
    (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p r.len)
    (live : r.Live memory (2^64-1)) (wire : r.unread memory = b::bs)
    (input : OperandReader (v 12) p r.len m (r.unread memory))
    (pool : d ≠ 0) (scan : v 11 = 1) (kind : b = 0x5c ∨ b = 0x5d ∨ b = 0x5e)
    (rom : Link.Rodata domain data bytes m)
    (stack : 0x1b088 ≤ v 2-256 ∨ v 2 ≤ 0x1b084)
    (cursor : 0x1b088 ≤ v 12+16 ∨ v 12+24 ≤ 0x1b084)
    (restore : b = 0x5e →
      Batch.GuardReads domain (nested start v p r.len d b bs) (consumed v r.len b bs m) d ∧
      (current = none → Batch.callCount (consumed v r.len b bs m) d = 0))
    (loaded : Batch.Loaded domain (nested start v p r.len d b bs) (consumed v r.len b bs m)
      d p table origin dir current)
    (bindings : Batch.Bindings domain (nested start v p r.len d b bs)
      d dir.cursorBanks.length (consumed v r.len b bs m)) :
    Returned text domain s v pc p r.len (ReleaseControl.frame dir current loops b bs) m := by
  rw [wire] at input
  have hit := code.route entry ram h input pool scan kind (h.jump (code.jump rom 3) stack cursor) bindings
  exact code.fromRange h live wire input hit (h.frame (routed_kept start _)) nested_sp h.args.2
    rfl scan kind restore loaded bindings

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
