import WalkExecAllAluReturn
import VerifierAluCode
import VerifierWalkAlu

/-! The header has paid for the instruction. Only the physical program reader advances by two bytes. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b x y : UInt8}

open ReleaseBatch CSource.Charge
variable {e : Main} {lengths storage take reader : Nat}

theorem Control.aluReader (ctrl : Control e (Cells e lengths storage))
    (image : e.text = Verifier.text) (bytes : e.bytes = rodata) (origin : e.addr = dataAddress)
    (start : e.start = walkStart)
    (code : ControlCode e.text e.bytes e.addr e.site e.start batchId 5693 take reader)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width) :
    AluReader e lengths storage 5693 (6819+78) := by
  intro k pos b x y rest st s a z work calls cursor w paid family bound
  have r : Grouped.Reader e.text e.start 6819 batchId.reader := by
    rw [image, start]; exact walk_alu
  have exec : Grouped.ExecCode (loadLinked e.text 0) 6819 := by
    rw [image]; exact alu_exec_code
  have pol : Grouped.PolicyCode (loadLinked e.text 0) 6819 5693 := by
    rw [image]; exact Grouped.policyCode
  have step := paid.op
  obtain ⟨header, tail⟩ := Scope.readByte paid.before.head
  rw [header] at step
  obtain ⟨abi, input⟩ := step.call.active step.args ctrl.entry step.state.driver
  rw [tail] at input
  obtain ⟨_, u, t, mem, link, frame, mode, machine, dest, data, left, right, hit⟩ :=
    r.execution abi step.hit input step.call.execute family
  have sp := step.args.sp
  have rd := step.call.reader
  have change := frame.same
  have writes : VisitWrites e.v mem z := fun i lo hi => change i (by omega) (by omega)
  have outer := step.frame.keepSpills (a := mem) (fun i lo hi => writes i (by omega) (by omega))
  have outside := space.rom
  have place : e.addr = 0x1bca0 := origin
  have rom : Link.Rodata e.domain dataAddress rodata mem := by
    rw [← origin, ← bytes]
    exact (step.state.rom.keep (fun i lo hi => writes i (by omega) (by omega))).toRodata
  have size : 3234 ≤ e.bytes.length := by rw [bytes]; decide +kernel
  have top : Grouped.layout.bottom w+80 = base w := Grouped.layout.top abi
  have location := frame.sp
  have align := abi.top
  have gap : 0x1c938+10 ≤ t 2 ∨ t 2+80 ≤ 0x1c938 := by
    clear image bytes origin
    omega
  have result := exec.select r.leaf.toImage pol abi hit frame rom gap
    mode machine bound left right
  rw [dest] at result
  unfold Grouped.Selected at result
  unfold AluRead
  cases decoded : Extensions.Alu.decode x y with
  | none =>
    rw [decoded] at result
    obtain ⟨_, _, n, fail, back⟩ := result
    have out := aluStatus step.args step.call outer (r.finish abi back n link)
    rw [fail] at out
    exact ⟨_, writes.range, (out.failed code.finish.status code.finish.image
      (by decide) (by decide)).free code.finish.status code.finish.exit code.finish.image⟩
  | some fields =>
    rw [decoded] at result
    match fields with
    | [kind,l,rhs] =>
      obtain ⟨_, f, q, after, args, mach, dst, live, same, call⟩ := result
      have delta := live.same
      have update : VisitWrites e.v after z := fun i lo hi => delta i (by omega) (by omega)
      have next := step.frame.keepSpills (a := after) (fun i lo hi => update i (by omega) (by omega))
      have read : ReadStep e.v after z := fun i lo hi _ => update i (by omega) hi
      refine ⟨q, after, aluCall r abi step.args step.call next link live args mach dst call, read, ?_⟩
      apply readArgs (args := [x,y]) step.state ctrl.entry place space read
      · have := ctrl.entry.top
        have := ctrl.entry.high
        have := ctrl.entry.machine
        exact step.state.budget.keep fun i lo hi => update i (by omega) (by omega)
      have advance := data.pos
      rw [rd, show e.v 2+10088+16 = e.v 2+10104 by omega] at advance
      rw [(read_same _ _ (fun i lo hi => same i (by omega))), advance]
      simp only [Scope.reader, List.length_cons, List.length_nil]
      omega
    | [] | [_] | [_,_] | _::_::_::_::_ => contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
