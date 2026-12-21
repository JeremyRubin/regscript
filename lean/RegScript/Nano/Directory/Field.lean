import RegScript.Nano.Directory.Advance

namespace RegScript.NanoBase.DirectoryCursor
open CandidateProbe

/-- An addressed load changes only the decoder packet. -/
theorem other_pin (r : Reader cap n) (cursor : List (Fin n)) (f g : Frame n)
    (ran : run (body r cursor) f = some g) (j : Fin n) (off : r.packet.localPin j = none) : g j = f j := by
  rw [body,run,Compile.selectRows_eq] at ran
  split at ran
  · rw [Layout.load_all _ _ r.disjoint,Option.bind_some,← Layout.link_put] at ran
    simp only [Option.map_eq_some_iff] at ran
    obtain ⟨v,_,rfl⟩ := ran
    simp [Layout.put,off]
  · contradiction

/-- Output row five contains the width as a little-endian byte. -/
theorem width_bit (f : Frame 56) (i : Fin 8) :
    f (Compile.wire (5 : Fin 7) i) = (Uleb.Packet.output f).2.testBit i.val := by
  change _ = (bits (fun j : Fin 8 => f (Compile.wire (5 : Fin 7) j))).getLsbD i.val
  exact (bits_at (fun j : Fin 8 => f (Compile.wire (5 : Fin 7) j)) i).symm

theorem limited_packet (r : Reader cap n) (cursor : List (Fin n)) (bs : Vector UInt8 cap)
    (f : Frame n) (enc : Encoded r f bs) (live : Nat) (fit : live ≤ cap) :
    let pos := address cursor 0 f
    ((run (body r cursor) f).map (fun g => Uleb.Packet.output (r.packet.get g))).bind
      (fun (v,w) => if pos+w≤live then some (v,pos+w) else none) =
    (ReleaseBatch.u32 ((bs.toList.take live).drop pos)).map
      (fun (v,rest) => (v,pos+((min live cap)-pos-rest.length))) := by
  let pos := address cursor 0 f
  let tail := bs.toList.drop pos
  let m := live-pos
  have mapped := congrArg (Option.map Prod.snd) (body_eq r cursor bs f enc)
  simp only [Option.map_map,Function.comp_def] at mapped
  change (Option.map _ (run _ _)).bind _ = _
  rw [mapped]
  have take : (bs.toList.take live).drop pos = tail.take m := by
    simp only [tail,m,List.drop_take]
  rw [take,u32_limit tail m (by simp [tail,m]; omega),Nat.min_eq_left fit]
  cases dec : ReleaseBatch.u32 tail with
  | none => rfl
  | some pair =>
    obtain ⟨v,rest⟩ := pair
    have backed := (ReleaseBatch.u32_suffix dec).length_le
    have length : tail.length=cap-pos := by simp [tail]
    have consumed : 0 < tail.length-rest.length := by
      unfold ReleaseBatch.u32 at dec
      cases d : ReleaseBatch.readDigits 5 tail with
      | none => simp [d] at dec
      | some p =>
        obtain ⟨n,s⟩ := p
        have strict {k : Nat} {xs rs : List UInt8} {x : Nat}
            (read : ReleaseBatch.readDigits k xs = some (x,rs)) : rs.length < xs.length := by
          cases k with
          | zero => contradiction
          | succ k =>
            cases xs with
            | nil => contradiction
            | cons b bs =>
              simp only [ReleaseBatch.readDigits] at read
              split at read
              · cases read; simp
              · cases sub : ReleaseBatch.readDigits k bs with
                | none => simp [sub] at read
                | some p =>
                  obtain ⟨h,r⟩ := p
                  have bound := (ReleaseBatch.digits_suffix sub).length_le
                  by_cases ok : h>0
                  · simp [sub,guard,ok] at read
                    obtain ⟨_,rfl⟩ := read; simp; omega
                  · simp [sub,guard,ok,failure] at read
        by_cases valid : n<2^32
        · simp [d,valid,Option.filter_some] at dec
          obtain ⟨_,rfl⟩ := dec
          have := strict d; omega
        · simp [d,valid,Option.filter_some] at dec
    have cursorFits : (pos+(tail.length-rest.length)≤live) ↔ tail.length-rest.length≤m := by dsimp [m]; omega
    change (if pos+(tail.length-rest.length)≤live then some (v,pos+(tail.length-rest.length)) else none) =
      (limit tail.length m (v,rest)).map (fun (x,remain) => (x,pos+(live-pos-remain.length)))
    simp only [cursorFits]
    by_cases got : tail.length-rest.length≤m
    · simp only [limit,got,if_true,Option.map_some,List.length_take,Option.some.injEq,Prod.mk.injEq,true_and]
      dsimp [m] at *
      omega
    · simp only [limit,got,if_false,Option.map_none]

end RegScript.NanoBase.DirectoryCursor
