import RegScript.CSource.Physical.Source
import RegScript.CSource.Physical.Capture

namespace RegScript.CSource.Physical
open VM ReleaseWords DeclaredBanks EffectSimulation

variable {ctx : Invocation}

private theorem capture_valid (t : Table) (id n : Nat) (good : t.valid)
    {spans : List Borrow} {next : Table} (h : t.capture id n = some (spans,next)) : next.valid := by
  cases found : t.banks[id]? with
  | none => simp [Table.capture,found] at h
  | some d =>
    by_cases enough : n ≤ d.count
    · obtain ⟨a,b,ok,_,valid,_,_⟩ := capture_table t id n d good found enough
      rw [ok] at h; cases h; exact valid
    · simp [Table.capture,found,guard,enough,failure] at h

private def group (m : Machine ctx) (n : Nat) (parts : List Bytes) :
    Option (List Bytes × Machine ctx) :=
  match found : m.cells.capture ctx.backing ctx.bankBytes m.table 0 n with
  | none => none
  | some (spans,t) =>
    have ok := (m.cells.capture_eq ctx.backing m.valid m.fits m.bound 0 n).symm.trans found
    let memory := m.cells.shared ctx.backing ctx.bankBytes t.arena
    let values := spans.map fun p => (ResidentRegisters.bankSpan ctx.backing p).bytes memory
    some (parts ++ values,{m with table := t,valid := capture_valid _ _ _ m.valid ok,
                                  fits := capture_fits m.fits ok})

private theorem group_view (m : Machine ctx) (n : Nat) (parts : List Bytes) :
    (group m n parts).map (fun (v,p) => (v,view p)) =
      (m.table.capture 0 n).map (fun (spans,next) =>
        (parts ++ spans.map (·.bytes next.arena),{view m with banks := next.view})) := by
  unfold group
  split
  · rename_i miss
    rw [m.cells.capture_eq ctx.backing m.valid m.fits m.bound] at miss
    rw [miss]; rfl
  · rename_i spans t hit
    rw [m.cells.capture_eq ctx.backing m.valid m.fits m.bound] at hit
    let memory := m.cells.shared ctx.backing ctx.bankBytes t.arena
    have same : spans.map (fun p => (ResidentRegisters.bankSpan ctx.backing p).bytes memory) =
        spans.map (·.bytes t.arena) := by
      apply List.map_congr_left
      intro p member
      have read := (ResidentRegisters.captured_span (b := ctx.backing) m.cells m.bound
        m.valid m.fits hit member).2
      exact read.trans (by rw [capture_arena hit])
    conv => rhs; rw [hit]
    dsimp only [Option.map]
    rw [same]
    rfl

private theorem group_preserves (n : Nat) (parts : List Bytes) :
    Preserves (ctx := ctx) (fun m => group m n parts) := by
  intro m a t hit
  dsimp only [group] at hit
  split at hit
  · cases hit
  · rename_i spans next got
    cases hit
    exact ⟨rfl,capture_slots ((m.cells.capture_eq ctx.backing m.valid m.fits m.bound 0 n).symm.trans got)⟩

def append (ord : Option Nat) (parts : List Bytes) (sel : UInt8) :
    {a : Action ctx (ReleaseMachine.appendSegment ord parts sel) // Preserves a.run} := by
  by_cases plural : 128 ≤ sel.toNat ∧ sel.toNat < 192
  · refine ⟨⟨fun m => if parts.length+(sel.toNat-127) ≤ 64 then group m (sel.toNat-127) parts else none, ?_⟩, by
      intro m a t h
      split at h
      · exact group_preserves _ _ m a t h
      · cases h⟩
    intro m
    have bank (d : Descriptor) (ok : m.table.banks[0]? = some d) :
        ((view m).banks[0]?) = some (d.view m.table.arena) := by simp [view, Table.view,ok]
    cases found : m.table.banks[0]? with
    | none =>
      have noBank : (view m).banks[0]? = none := by simp [view,Table.view,found]
      have empty : m.table.capture 0 (sel.toNat-127) = none := by simp [Table.capture,found]
      by_cases room : parts.length+(sel.toNat-127) ≤ 64 <;>
        simp [room,group_view,empty,ReleaseMachine.appendSegment,plural,ReleaseMachine.bank,
          StateT.bind,bind,noBank]
    | some d =>
      have count : (d.view m.table.arena).values.length = d.count := by
        simp [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view]
      by_cases room : parts.length+(sel.toNat-127) ≤ 64
      · by_cases enough : sel.toNat-127 ≤ d.count
        · obtain ⟨spans,next,cap,_,actual⟩ := append_capture m.table (view m) d ord parts sel
            m.valid rfl found plural enough room
          rw [MemoryServices.append_eq] at actual
          simp [room,group_view,cap,actual]
        · have high : ¬sel.toNat ≤ d.count+127 := by omega
          have empty : m.table.capture 0 (sel.toNat-127) = none := by simp [Table.capture,found,guard,high,failure]
          simp [room,group_view,empty,ReleaseMachine.appendSegment,plural,ReleaseMachine.bank,
            StateT.bind,bind,bank _ found,count,high,guard,failure]
          rfl
      · simp [room,ReleaseMachine.appendSegment,plural,ReleaseMachine.bank,
          StateT.bind,bind,bank _ found,guard,failure]
        rfl
  · unfold ReleaseMachine.appendSegment
    rw [if_neg plural]
    refine ⟨bindAction (guardAction _) (fun _ => bindAction (source ord sel)
      (fun v => pureAction (parts++[v]))),?_⟩
    exact preserves_bind (preserves_guard _) fun _ =>
      preserves_bind (select ord sel).preserves_load fun _ => preserves_pure _

private def foldAction (f : α → β → ReleaseMachine.Op α) (get : ∀ a b, Action ctx (f a b)) :
    (xs : List β) → (a : α) → Action ctx (xs.foldlM f a)
  | [], a => pureAction a
  | b::bs, a => bindAction (get a b) fun x => foldAction f get bs x

private theorem fold_preserves (f : α → β → ReleaseMachine.Op α) (get : ∀ a b, Action ctx (f a b))
    (keep : ∀ a b, Preserves (get a b).run) (xs : List β) (a : α) :
    Preserves (foldAction f get xs a).run := by
  induction xs generalizing a with
  | nil => exact preserves_pure _
  | cons b bs ih => exact preserves_bind (keep a b) ih

def segmentList (ord : Option Nat) (count : Nat) : Action ctx (ReleaseMachine.segmentList ord count) := by
  unfold ReleaseMachine.segmentList
  apply bindAction (guardAction _); intro _
  apply bindAction (debit _); intro _
  apply bindAction (foldAction _ (fun parts _ =>
    bindAction codeByte fun sel => (append ord parts sel).val) _ _)
  intro parts
  exact bindAction (debit _) fun _ => pureAction parts

theorem preserves_segmentList (ord : Option Nat) (n : Nat) :
    Preserves (segmentList (ctx := ctx) ord n).run := by
  unfold segmentList
  apply preserves_bind (preserves_guard _); intro _
  apply preserves_bind (preserves_debit _); intro _
  apply preserves_bind
  · apply fold_preserves
    intro parts _
    exact preserves_bind preserves_byte (fun sel => (append ord parts sel).property)
  · intro _
    exact preserves_bind (preserves_debit _) (fun _ => preserves_pure _)

def segments (ord : Option Nat) : Action ctx (ReleaseMachine.segments ord) :=
  bindAction codeByte fun n => segmentList ord n.toNat

theorem preserves_segments (ord : Option Nat) : Preserves (segments (ctx := ctx) ord).run :=
  preserves_bind preserves_byte fun n => preserves_segmentList ord n.toNat

end RegScript.CSource.Physical
