import RegScript.CSourceMixedWalk
import RegScript.CSourceBaseValueWindow

namespace RegScript.CSource.MixedExec
open VM

private theorem dispatch_len (e : Env σ) (s : State σ) (op : Instruction) (ord : Option UInt8)
    (tail : Bytes) {max : Nat} (live : s.code.Live e.program max)
    (input : s.code.unread e.program = op.args ++ tail) {out}
    (got : dispatch e s op.header ord = some out) : out.code.len = s.code.len := by
  rcases op with ⟨h,args,sup⟩
  change dispatch e s h ord = some out at got
  change s.code.unread e.program = args ++ tail at input
  cases src : ScanHeader.policyDest? h with
  | some dst =>
    simp only [dispatch, src, bind, Option.bind_eq_some_iff, Prod.exists] at got
    obtain ⟨kind, r, read, _, _, _, _, run⟩ := got
    have spec := Reader.byte_spec live
    rw [read] at spec
    have l : r.Live e.program max := by
      cases bs : s.code.unread e.program <;> rw [bs] at spec <;> cases spec
      rename_i rel
      exact rel.2.1
    have width : r.len = s.code.len := by
      rw [PolicyRead.byte_step live] at read
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp read
      cases eq; rfl
    apply Eq.trans _ width
    split at run
    · exact congrArg Span.len (SigSite.scalar_span e {s with code := r} ord l run)
    · exact congrArg Span.len (PolicyExec.call_span e {s with code := r} ord dst kind run)
  | none =>
    simp only [dispatch, src, bind, Option.bind_eq_some_iff] at got
    obtain ⟨_, _, run⟩ := got
    cases sup with
    | byte n f => rw [byte_body_reader e s h n ord f live tail input run]; rfl
    | equal enc f _ =>
      have selected : BaseExec.route (h.toNat / 16) = .helper .verifyEqual := by rw [f]; rfl
      simp only [body, ScanHeader.baseArgs_eq, selected, Option.map_eq_some_iff, Prod.exists] at run
      obtain ⟨r,w,called,rfl⟩ := run
      change r.len = s.code.len
      rw [VerifyEqual.call_reader enc tail live input called]; rfl
    | digits _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact BaseValue.digits_len run
    | joinBits _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact BaseValue.joinBits_len run
    | slice _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact BaseValue.slice_len run
    | path _ _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact HashExec.path_len run
    | chain _ _ _ _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact HashExec.chain_len run
    | hash _ _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact HashExec.vector_len run
    | join _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact BaseValue.join_len run
    | sumAbs _ _ _ f =>
      simp only [body, ScanHeader.baseArgs_eq, f] at run
      exact BaseValue.sumAbs_len run
    | sigSite sel eq _ _ => subst h; contradiction
    | policy _ _ f _ => rw [ScanHeader.policyDest_eq _ f] at src; contradiction

/-- Every successful ordinary header retains the enclosing physical range. -/
theorem header_len (e : Env σ) (s : State σ) (op : Instruction) (ord : Option UInt8)
    (tail : Bytes) {max : Nat} (live : s.code.Live e.program max)
    (input : s.code.unread e.program = op.header :: (op.args ++ tail)) {out}
    (got : headerCall e s ord = some out) : out.code.len = s.code.len := by
  obtain ⟨read, live', suffix⟩ := BaseValue.advance live input
  simp only [headerCall, read, bind, Option.bind_some, Option.bind_eq_some_iff, Prod.exists] at got
  obtain ⟨_, paid, _, _, _, run⟩ := got
  exact dispatch_len e {s with code := s.code.skip 1, work := paid} op ord tail live' suffix run

end RegScript.CSource.MixedExec
