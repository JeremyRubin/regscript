import InputAuthRun
import InputAuthLinked

/-! In standalone mode the reserve call follows authentication. The
  program length and physical count travel through separate spill slots. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM} {caller w : Registers}
  {start fuel base pc callback user wire bytes : Nat}

def NoPool (c : List Insn) (start : Nat) :=
  ∀ op w, runSegment c op 2 (start+129) w =
    (.write 8 (op.plus (w 2) 0) (w 29) <|
      .read 8 (op.plus (w 2) 440) fun bytes =>
        .tail (address (start+131)) (put w 12 bytes))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem input_no_pool : NoPool code inputBase := by
  intro op w
  rfl

theorem AuthCode.standalone (code : AuthCode (loadLinked text 0) start)
    (direct : NoPool (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthData domain base w m callback user wire bytes) (null : w 15 = 0)
    (outside : (loadLinked text 0).length ≤ callback) :
    let a := authRAM m base w
    AuthWrites base a m ∧ SavedArgs a base w wire bytes ∧
      ThroughAuth text domain s a w start callback user wire bytes
        (fun ok back => ∃ t, AuthReturn domain base start caller a wire ok back t) := by
  have := stack.top
  have := stack.room
  have addr (n : Nat) (small : n ≤ 440) : rv.plus base n = base+n :=
    Nat.mod_eq_of_lt (by omega)
  have first : Link.AtPC text domain s (fuel+5) (start+129) w (authSpills m base w) := by
    apply hit.then_segment image (by decide)
    rw [code.pooled, fixed.sp, addr 48 (by decide), addr 16 (by decide), addr 40 (by decide),
      addr 32 (by decide), if_pos null]
    iterate 4 refine Link.Reaches.store rfl ?_
    exact Link.Reaches.tail _ _ _ _
  have next : Link.AtPC text domain s (fuel+7) (start+131) (put w 12 bytes)
      (countRAM m base w) := by
    apply first.then_segment image (k := 2) (by decide)
    rw [direct, fixed.sp, addr 0 (by decide), addr 440 (by decide)]
    refine Link.Reaches.store rfl ?_
    exact Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
      (((countRAM.keep (w := w)).read 8 (base+440) (by omega)).trans args.length)
      (Link.Reaches.tail _ _ _ _)
  have live := fixed.write 12 bytes rfl
  have reached := code.invoke image hit stack args outside next live rfl rfl rfl
  have pw : wire < 2^64 := args.program ▸ read_fits m 8 _
  refine ⟨authRAM.keep, authRAM.saved args hit, _, _, reached, ?_, ?_⟩
  · exact ⟨rfl, rfl, Nat.mod_eq_of_lt pw, rfl,
      Nat.mod_eq_of_lt (authWord hit 5 (by decide)), rfl,
      Nat.mod_eq_of_lt (authWord hit 7 (by decide)), Nat.mod_eq_of_lt (authWord hit 6 (by decide))⟩
  intro ok back t ready ram same bit
  exact ⟨t, ready, ram, live.afterAuth same, same 8 (by decide) rfl, bit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
