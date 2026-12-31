import ExecShaResumeHeader

/-! Store the reconstructed context and check both the high bits of the count and its low six bits against the serialized size. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

structure Decoded (w : Registers) (xs : Bytes) : Prop where
  a : rv.low (w 29) = (unpack xs).words.a.toNat
  b : rv.low (w 13) = (unpack xs).words.b.toNat
  c : rv.low (w 14) = (unpack xs).words.c.toNat
  d : rv.low (w 15) = (unpack xs).words.d.toNat
  e : rv.low (w 16) = (unpack xs).words.e.toNat
  f : rv.low (w 17) = (unpack xs).words.f.toNat
  g : rv.low (w 5) = (unpack xs).words.g.toNat
  h : rv.low (w 12) = (unpack xs).words.h.toNat
  count : rv.join (w 11) (w 10) = (unpack xs).count
  high : rv.right (w 11) 61 = (unpack xs).count / 2^61
  byte : w 10 = atByte xs 32

theorem assembled.decoded (w : Registers) (xs : Bytes) (room : 40 ≤ xs.length) :
    Decoded (assembled rv w xs) xs := by
  obtain ⟨a,b,c,d,e,f,g,h,k,y⟩ := assembled.fields rv w xs
  obtain ⟨a',b',c',d',e',f',g',h'⟩ := words8 xs room
  obtain ⟨count,upper,_⟩ := count8 xs room
  exact ⟨a.trans a',b.trans b',c.trans c',d.trans d',e.trans e',f.trans f',g.trans g',
    h.trans h',(congr (congrArg rv.join k) y).trans count,
    (congrArg (fun n => rv.right n 61) k).trans upper,y⟩

def decodedRAM (sp : Nat) (m : RAM) (xs : Bytes) :=
  storeLE (Update.writeState m (sp+72) (unpack xs).words) 8 (sp+168) (unpack xs).count

theorem decodedRAM.keep (sp : Nat) (m : RAM) (xs : Bytes) {j : Nat}
    (away : j < sp+72 ∨ sp+176 ≤ j) : decodedRAM sp m xs j = m j :=
  (store_outside _ _ _ _ _ (by omega)).trans (Update.writeState.keep _ _ _ (by omega))

theorem decodedRAM.state (sp : Nat) (m : RAM) (xs : Bytes) :
    Update.Stored (decodedRAM sp m xs) (sp+72) (unpack xs).words :=
  (Update.writeState.get _ _ _).keep (fun j lo hi => store_outside _ _ _ _ _ (by omega))

theorem decodedRAM.count (sp : Nat) (m : RAM) (xs : Bytes) (room : 40 ≤ xs.length) :
    readLE (decodedRAM sp m xs) 8 (sp+168) = (unpack xs).count :=
  read_store _ _ _ _ (count8 xs room).2.2

theorem Code.recover (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+135) w m)
    (live : Reading domain v w pc sp m) (decoded : Decoded w xs) :
    ∃ t, Reading domain v t pc sp (decodedRAM sp m xs) ∧ t 10 = atByte xs 32 ∧
      Link.AtPC text domain s (fuel+12)
        (if (unpack xs).count / 2^61 ≠ 0 then start+252 else start+147) t (decodedRAM sp m xs) := by
  have after := live.keep (a := decodedRAM sp m xs)
    (fun j lo hi => decodedRAM.keep _ _ _ (by omega))
  let t := stateRegs rv w
  have ready : Reading domain v t pc sp (decodedRAM sp m xs) := by
    unfold t stateRegs
    iterate 2 refine Reading.set ?_ _ _ (by decide)
    exact after
  refine ⟨t,ready,decoded.byte,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.state,live.ptr,decoded.a,decoded.b,decoded.c,decoded.d,decoded.e,decoded.f,decoded.g,
    decoded.h,decoded.count,decoded.high]
  simp (disch := decide) only [live.stack.addr]
  iterate 9 refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.validateSize (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+147) w m)
    (live : Reading domain v w pc sp m) (params : Params v sp m)
    (len : v 11 = xs.length) (room : 40 ≤ xs.length) (byte : w 10 = atByte xs 32) :
    ∃ t, Reading domain v t pc sp m ∧ t 10 = xs.length ∧
      Link.AtPC text domain s (fuel+4)
        (if xs.length ≠ (unpack xs).count % 64 + 40 then start+252 else start+151) t m := by
  let t := sizeRegs rv w xs.length
  have ready : Reading domain v t pc sp m := by
    unfold t sizeRegs
    iterate 3 refine Reading.set ?_ _ _ (by decide)
    exact live
  refine ⟨t,ready,rfl,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.size,live.ptr,live.stack.addr (by decide)]
  refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega))
    (params.size.trans len) ?_
  dsimp only
  rw [byte,lowBits xs room,show rv.plus ((unpack xs).count % 64) 40 =
    (unpack xs).count % 64 + 40 from Nat.mod_eq_of_lt (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
