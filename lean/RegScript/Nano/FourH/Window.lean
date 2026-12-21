import RegScript.Nano.FourH.History
import RegScript.Nano.FourH.Recent

namespace RegScript.NanoBase.Auth.Stream
open FourH (Recent Token Distance)
open BankProgram WordFrame

structure Window (frame cap : Nat) where
  history : Layout (rows cap*64) frame
  recent : Layout (rows 0*64) frame
  offHistory : ∀ i, recent.localPin (history.pin i) = none
  offRecent : ∀ i, history.localPin (recent.pin i) = none

structure Window.Holds (w : Window frame c) (r : Recent) (xs : Bytes) (f : Frame frame) : Prop where
  history : History.Live c xs (w.history.get f)
  recent : RecentRows.observe (w.recent.get f) = r

def Window.emit (w : Window frame c) (pos : Nat) : Token Distance → Body frame
  | .literal b => w.history.link (History.emit c pos (.literal b))
  | .copy n kind => RecentRows.choose w.recent pos kind fun d =>
    .seq (w.history.link (History.emit c pos (.copy n d))) (w.recent.link (RecentRows.update kind d))

theorem elsewhere (dst : Layout n frame) (src : Layout m frame) (off : ∀ i, dst.localPin (src.pin i) = none)
    (f : Frame frame) (s : Frame n) : src.get (dst.put f s) = src.get f := by
  funext i; simp [Layout.get,Layout.put,off]

theorem Window.emit_eq (w : Window frame c) (r : Recent) (xs : Bytes) (f : Frame frame) (ok : w.Holds r xs f)
    (bound : c < 2^64) (room : xs.length ≤ c) (t : Token Distance) (P : Frame frame → Prop) (initial : P f)
    (storeH : ∀ g s, P g → P (w.history.put g s)) (storeR : ∀ g s, P g → P (w.recent.put g s)) :
    Option.Rel (fun g ys => w.Holds (FourH.unpack r t).2 ys g ∧ P g)
      (run (w.emit xs.length t) f) (FourH.emit c xs (FourH.unpack r t).1) := by
  cases t with
  | literal b =>
    have h := History.emit_eq c xs _ ok.history bound (.literal b)
    rw [Window.emit,Layout.link_eq]
    cases ran : run (History.emit c xs.length (.literal b)) (w.history.get f) <;>
      cases e : FourH.emit c xs (.literal b) <;> simp only [ran,e] at h
    · change Option.Rel _ none (FourH.emit c xs (.literal b)); rw [e]; exact .none
    · cases h
    · cases h
    · rename_i hist ys
      change Option.Rel _ (some (w.history.put f hist)) (FourH.emit c xs (.literal b))
      rw [e]; apply Option.Rel.some
      have held := Option.rel_some_some.mp h
      exact ⟨⟨by simpa using held,by simpa only [elsewhere _ _ w.offRecent,FourH.unpack] using ok.recent⟩,storeH _ _ initial⟩
  | copy n kind =>
    let d := (FourH.resolve r kind).1
    rw [Window.emit,RecentRows.choose_eq _ _ _ _ _ r ok.recent]
    change Option.Rel (fun g ys => w.Holds (FourH.resolve r kind).2 ys g ∧ P g)
      (if d ≤ xs.length then run (.seq (w.history.link (History.emit c xs.length (.copy n d)))
        (w.recent.link (RecentRows.update kind d))) f else none) (FourH.emit c xs (.copy n d))
    by_cases backed : d ≤ xs.length
    · rw [if_pos backed,run,w.history.link_eq]
      have h := History.emit_eq c xs _ ok.history bound (.copy n d)
      cases ran : run (History.emit c xs.length (.copy n d)) (w.history.get f) <;>
        cases e : FourH.emit c xs (.copy n d) <;> simp only [ran,e] at h
      · exact .none
      · cases h
      · cases h
      · rename_i hist ys
        have held := Option.rel_some_some.mp h
        let mid := w.history.put f hist
        have fresh : w.recent.get mid = w.recent.get f := elsewhere _ _ w.offRecent _ _
        have moved :=  RecentRows.update_eq kind (w.recent.get f) r ok.recent d rfl (by omega)
        obtain ⟨s,updated,recOK⟩ := moved
        change Option.Rel _ (run (w.recent.link (RecentRows.update kind d)) mid) (some ys)
        rw [Layout.link_eq,fresh,updated,Option.map_some]
        apply Option.Rel.some
        have preserved := elsewhere w.recent w.history w.offHistory mid s
        refine ⟨⟨?_,?_⟩,storeR _ _ (storeH _ _ initial)⟩
        · simpa only [preserved,mid,Layout.get_put] using held
        · rw [Layout.get_put]; exact recOK
    · simp [backed,FourH.emit]

end RegScript.NanoBase.Auth.Stream
