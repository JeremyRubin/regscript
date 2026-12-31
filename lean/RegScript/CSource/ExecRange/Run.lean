import RegScript.CSource.ExecRange.Header
import RegScript.CSource.ExecRange.Branch
import RegScript.CSource.ExecRange.Repeat
import RegScript.ReleaseRepeatBounds

namespace RegScript.CSource.ExecRange
open ReleaseExecHeader Driver ReleaseControl Native

private theorem span_size (wire : Bytes) (pos lim : Nat) (bound : lim ≤ wire.length) :
    (rangeBytes wire pos lim).length = lim-pos := by
  simp [rangeBytes, Nat.min_eq_left (show lim-pos ≤ wire.length-pos by omega)]

/-- Every preflight-complete range executes the exact production header and
frame transitions up to its endpoint, under the actual inherited depth. The
caller can start in the middle of a program with arbitrary lower scratch. -/
theorem checked {decode : FrameReader} [FrameGrammar decode] (e : Effects σ) (call : Invoke σ) (d : Directory) (defn : Option Nat)
    (outer : List Nat) (wire : Bytes) {reader : Transition σ}
    (agree : OnFrame decode e call d defn outer wire reader) (floor : Nat) (size : wire.length ≤ 4000000) (fuel pos lim : Nat)
    (bs : Bytes) (ords : List Nat) (ifs : Nat) (a : Machine σ)
    (at_ : At outer ords ifs pos lim a) (base : floor ≤ a.depth.toNat) (pcBound : pos ≤ lim) (bound : lim ≤ wire.length)
    (window : rangeBytes wire pos lim = bs) (loopsOk : ords.length ≤ 4) (ifsOk : ifs ≤ 32)
    (scanned : scanBytes d defn fuel ⟨ords.length,ifs⟩ bs decode = .complete) :
    Result (guarded floor (stepWith reader)) a lim
      (ReleaseReplay.range d defn e call fuel pos ⟨ords.length,ifs⟩ bs ords ifs a.payload decode) := by
  have length := (congrArg List.length window).symm.trans (span_size wire pos lim bound)
  induction fuel generalizing pos lim bs ords ifs a with
  | zero =>
    cases bs with
    | nil =>
      have close : pos = lim := by simp at length; omega
      exact ⟨a,.done a,at_.pc.trans close,.refl a,rfl⟩
    | cons => cases scanned
  | succ fuel ih =>
    cases bs with
    | nil =>
      have close : pos = lim := by simp at length; omega
      exact ⟨a,.done a,at_.pc.trans close,.refl a,rfl⟩
    | cons h tail =>
      simp only [List.length_cons] at length
      have inside : pos < lim := by omega
      have narrow : lim < 2^32 := by omega
      let walk := guarded floor (stepWith reader)
      have resume (mid : Nat) (rest : Bytes) (ends : rangeBytes wire mid lim = rest) (fits : mid ≤ lim)
          (good : scanBytes d defn fuel ⟨ords.length,ifs⟩ rest decode = .complete)
          (out : Option σ) (run : Result walk a mid out) :
          Result walk a lim (out.bind (fun u => ReleaseReplay.range d defn e call fuel mid ⟨ords.length,ifs⟩ rest ords ifs u decode)) := by
        apply run.bind
        intro u b _ pc kept pay
        rw [← pay]
        apply ih mid lim rest ords ifs b (at_.next kept pc) (kept.depth ▸ base) fits bound ends loopsOk ifsOk good
        exact (congrArg List.length ends).symm.trans (span_size wire mid lim bound)
      simp only [scanBytes] at scanned
      simp only [ReleaseReplay.range]
      cases head : decode d defn ords.length h tail with
      | none => rw [head] at scanned; cases scanned
      | some f =>
        rw [head] at scanned
        simp only [bind, Option.bind_some]
        have raw := headerAt e call d defn outer ords ifs pos lim wire tail h a at_ inside bound size window f head agree
        have current : a.pos < a.limit := by rw [UInt64.lt_iff_toNat_lt, at_.pc, at_.endPC]; exact inside
        have masked : walk a = stepWith reader a := by simp [walk,guarded,current]
        have once := masked.trans raw
        have part := FrameGrammar.parts (read := decode) d defn ords.length h tail f head
        cases action : ReleaseReplay.enter e call ords ifs pos h a.payload f with
        | none =>
          rw [action] at once
          exact Runs.invalid once
        | some act =>
          rw [action] at once
          have moved (c : Machine σ) (mat : materialize a tail f act = some c) :
              walk a = some (.more,c) := by simpa only [Option.bind_some, mat] using once
          have shape := enter_fits _ _ _ _ _ _ _ _ _ action
          cases f with
          | special atom rest =>
            cases act with
            | loop | branch => cases shape
            | atom u =>
              change tail = tail.take (tail.length-rest.length) ++ rest at part
              have after := rangeBytes_split wire pos lim (h::tail.take (tail.length-rest.length)) rest pcBound bound
                (window.trans (congrArg (h::·) part))
              have n : rest.length ≤ tail.length := by
                have len := congrArg List.length part; simp at len; omega
              have w : (h::tail.take (tail.length-rest.length)).length = 1+tail.length-rest.length := by simp; omega
              rw [w] at after
              have shift : pos+(1+tail.length-rest.length) = pos+1+tail.length-rest.length := by omega
              rw [shift] at after
              have prefix_ := advance walk a u (1+tail.length-rest.length) pos at_.pc (by omega) (moved _ rfl)
              rw [shift] at prefix_
              exact resume _ _ after.2.1 after.2.2 scanned (some u) prefix_
          | ordinary f =>
            cases f with
            | success => cases act <;> cases shape
            | op args rest =>
              cases act with
              | loop | branch => cases shape
              | atom u =>
                change tail = args++rest at part
                have after := rangeBytes_split wire pos lim (h::args) rest pcBound bound
                  (window.trans (congrArg (h::·) part))
                have w : pos+(h::args).length = pos+1+args.length := by simp; omega
                rw [w] at after
                have prefix_ := advance walk a u (1+args.length) pos at_.pc (by omega) (moved _ rfl)
                rw [← Nat.add_assoc] at prefix_
                exact resume _ _ after.2.1 after.2.2 scanned (some u) prefix_
            | loop count body rest =>
              cases act with
              | atom | branch => cases shape
              | loop u =>
                dsimp only at scanned
                split at scanned
                · cases scanned
                · rename_i under
                  change ¬ords.length ≥ 4 at under
                  cases childScan : scanBytes d defn fuel ⟨ords.length+1,ifs⟩ body decode with
                  | marker | invalid => rw [childScan] at scanned; cases scanned
                  | complete =>
                    rw [childScan] at scanned
                    obtain ⟨pre,width,joined⟩ := part
                    have after := rangeBytes_split wire pos lim (h::pre) (body++rest) pcBound bound
                      (window.trans (congrArg (h::·) joined))
                    have headerSize : pos+(h::pre).length = pos+3 := by simp [width]
                    rw [headerSize] at after
                    obtain ⟨childRange,tailRange,fits⟩ :=
                      rangeBytes_split wire (pos+3) lim body rest after.2.2 bound after.2.1
                    let child ord st := ReleaseReplay.range d defn e call fuel (pos+3) ⟨ords.length+1,ifs⟩ body (ord::ords) ifs st decode
                    have loop := repeatInstruction reader outer at_ floor base count body rest tail u ifsOk
                      (Nat.lt_of_not_ge under) (FrameGrammar.loop (read := decode) d defn _ h count _ _ _ head) fits narrow moved child
                      (by
                        intro ord c _ atBody
                        apply ih (pos+3) (pos+3+body.length) body (ord::ords) ifs c atBody
                          (by rw [atBody.depth]; have := at_.depth; simp; omega) (by omega) (by omega) childRange (by simp; omega) ifsOk childScan
                        exact (congrArg List.length childRange).symm.trans (span_size _ _ _ (by omega)))
                    exact resume _ _ tailRange fits scanned _ loop
            | branch selector width yes no rest =>
              cases act with
              | atom | loop => cases shape
              | branch truth u =>
                dsimp only at scanned
                split at scanned
                · cases scanned
                · rename_i under
                  change ¬ifs ≥ 32 at under
                  cases left : scanBytes d defn fuel ⟨ords.length,ifs+1⟩ yes decode with
                  | marker | invalid => rw [left] at scanned; cases scanned
                  | complete =>
                    rw [left] at scanned
                    cases right : scanBytes d defn fuel ⟨ords.length,ifs+1⟩ no decode with
                    | marker | invalid => rw [right] at scanned; cases scanned
                    | complete =>
                      rw [right] at scanned
                      obtain ⟨pre,length_,joined⟩ := part
                      have after := rangeBytes_split wire pos lim (h::pre) (yes++(no++rest)) pcBound bound
                        (window.trans (congrArg (h::·) joined))
                      have headerSize : pos+(h::pre).length = pos+width := by simp; omega
                      rw [headerSize] at after
                      obtain ⟨yesRange,afterYes,midFits⟩ :=
                        rangeBytes_split _ _ _ yes (no++rest) after.2.2 bound after.2.1
                      obtain ⟨noRange,endRange,endFits⟩ :=
                        rangeBytes_split _ _ _ no rest midFits bound afterYes
                      let child st := if truth then
                        ReleaseReplay.range d defn e call fuel (pos+width) ⟨ords.length,ifs+1⟩ yes ords (ifs+1) st decode
                        else ReleaseReplay.range d defn e call fuel (pos+width+yes.length) ⟨ords.length,ifs+1⟩ no ords (ifs+1) st decode
                      have run := branchInstruction reader outer ords ifs pos lim width tail yes no rest
                        selector truth u a at_ floor base narrow endFits (Nat.lt_of_not_ge under) loopsOk moved child
                        (by
                          intro c inside
                          cases truth <;> simp only [child, Bool.false_eq_true, if_false, if_true] at inside ⊢
                          · apply ih (pos+width+yes.length) (pos+width+yes.length+no.length) no ords (ifs+1) c inside (by rw [inside.depth]; have := at_.depth; omega) (by omega) (by omega) noRange loopsOk (by omega) right
                            exact (congrArg List.length noRange).symm.trans (span_size _ _ _ (by omega))
                          · apply ih (pos+width) (pos+width+yes.length) yes ords (ifs+1) c inside (by rw [inside.depth]; have := at_.depth; omega) (by omega) (by omega) yesRange loopsOk (by omega) left
                            exact (congrArg List.length yesRange).symm.trans (span_size _ _ _ (by omega)))
                      have done := resume _ _ endRange endFits scanned _ run
                      cases truth <;> exact done

end RegScript.CSource.ExecRange
