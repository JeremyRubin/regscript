import RegScript.BankPlan
import RegScript.Nano.Directory.Loop

namespace RegScript.NanoBase.DirectoryMachine

abbrev Registers (cap : Nat) := DirectoryFile.State cap rows
abbrev val (s : Registers cap) (r : Row) := (s.word r).toNat

/-- Snapshot just the immutable input of an executing directory. -/
structure Input (s : Registers cap) (w : ReleaseDirectory.Wire) : Prop where
  fit : val s live ≤ cap
  data : wire s = w

theorem Input.size {s : Registers cap} {w} (input : Input s w) : w.length = val s live := by
  rw [←input.data]; simp [wire,input.fit,val] 

theorem Input.set {s : Registers cap} {w} (h : Input s w) {r : Row} (off : live≠r) (v : BitVec 32) :
    Input (s.set r v) w := by
  have same : (s.set r v).word live=s.word live := by simp [DirectoryFile.State.set,off]
  exact ⟨by simpa only [val,same] using h.fit,by simpa only [wire,DirectoryFile.State.set,off,if_false] using h.data⟩

theorem field_source (r : Row) {s : Registers cap} {w} (input : Input s w) :
    fieldStep r s = (DirectoryPosition.read w (val s position)).map
      (fun (v,next) => setNat (setNat s r v) position next) := by
  rw [fieldStep,readValue_eq s input.fit,input.data]

theorem field_preserves (r q : Row) (s t : Registers cap) (ok : fieldStep r s=some t)
    (row : q≠r) (pos : q≠position) : t.word q=s.word q := by
  unfold fieldStep at ok
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp [setNat,DirectoryFile.State.set,row,pos]

theorem place_facts (used c k : Nat) (b : ReleaseDirectory.Bank) (ok : ReleaseDirectory.place used c k=some b) :
    b.offset=used ∧ b.capacity=k ∧ b.width≤520 ∧ b.stride≤522 ∧ used+k*b.stride≤520000 := by
  obtain ⟨off,cap,valid,_⟩ := ReleaseDirectory.place_ok ok
  have stride := valid.2.2.2.1
  have width := valid.2.1
  have room := valid.2.2.2.2
  rw [ReleaseDirectory.Bank.endOffset,off,cap,Nat.mul_comm] at room
  refine ⟨off,cap,width,?_,room⟩
  rw [←stride,BankStorage.Shape.stride];change b.width+(if b.variable then 2 else 0)≤522
  split <;> omega

private theorem bank_val (i : Fin 64) (field : Fin 5) : (bankRow i field).val≥9 := by
  show 9≤9+5*i.val+field.val; omega

private theorem bank_rows {i j : Fin 64} {c d : Fin 5} :
    bankRow i c = bankRow j d ↔ i=j ∧ c=d := by
  constructor
  · intro h
    have same := congrArg Fin.val h
    have hc := c.isLt; have hd := d.isLt
    change 9+5*i.val+c.val=9+5*j.val+d.val at same
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def descriptorAt (s : Registers cap) (i : Fin 64) : ReleaseDirectory.Bank :=
  ⟨val s (bankRow i 0),val s (bankRow i 1),val s (bankRow i 2),val s (bankRow i 3),val s (bankRow i 4)⟩

private theorem old (s : Registers cap) (i : Fin 64) (b : ReleaseDirectory.Bank) (next : Nat)
    (r : Row) (sep : ∀ c, r≠bankRow i c) (off : r≠arena) : (putBank i s b next).word r=s.word r := by
  simp [putBank,setNat,DirectoryFile.State.set,sep,off]

theorem putBank_keeps (s : Registers cap) (i : Fin 64) (b : ReleaseDirectory.Bank) (next : Nat)
    (r : Row) (special : r.val<9) (off : r≠arena) : (putBank i s b next).word r=s.word r :=
  old _ _ _ _ _ (fun c eq => by have := bank_val i c; rw [←eq] at this; omega) off

private theorem different (s : Registers cap) (i j : Fin 64) (b : ReleaseDirectory.Bank) (next : Nat) (sep : j≠i) :
    descriptorAt (putBank i s b next) j = descriptorAt s j := by
  have same (field : Fin 5) := old s i b next (bankRow j field)
    (fun c eq => sep (bank_rows.mp eq).1) (fun eq => by have h := bank_val j field; rw [eq] at h; contradiction)
  simp only [descriptorAt,val,same]

private theorem current (s : Registers cap) (i : Fin 64) (b : ReleaseDirectory.Bank) (next : Nat)
    (offset : b.offset<2^32) (amt : b.capacity<2^32) (width : b.widthWord<2^32) (stride : b.stride<2^32) (cursors : b.cursorCount<2^32) :
    descriptorAt (putBank i s b next) i=b := by
  have away (c : Fin 5) : bankRow i c ≠ arena := fun eq => by have h := bank_val i c; rw [eq] at h; contradiction
  cases b
  simp [descriptorAt,putBank,setNat,val,DirectoryFile.State.set,away,bank_rows,
    Nat.mod_eq_of_lt offset,Nat.mod_eq_of_lt amt,Nat.mod_eq_of_lt width,Nat.mod_eq_of_lt stride,Nat.mod_eq_of_lt cursors]

private theorem descriptor_field (s : Registers cap) (i : Fin 64) {r : Row} (small : r.val<9) (v : Nat) :
    descriptorAt (setNat s r v) i=descriptorAt s i := by
  have off (c : Fin 5) : bankRow i c ≠ r := fun eq => by have h := bank_val i c; rw [eq] at h; omega
  simp [descriptorAt,setNat,val,DirectoryFile.State.set,off]

/-- One row in the release parser; its two field reads are canonical
and its bank allocation is independent of all later entries. -/
def oneBank (w : ReleaseDirectory.Wire) (used pos : Nat) := do
  let (c,p) ← DirectoryPosition.read w pos
  let (k,q) ← DirectoryPosition.read w p
  let b ← ReleaseDirectory.place used c k
  return (b,used+k*b.stride,q)

structure BankChange (w : ReleaseDirectory.Wire) (s : Registers cap) (i : Fin 64) (t : Registers cap)
    (res : ReleaseDirectory.Bank × Nat × Nat) : Prop where
  backing : Input t w
  cursor : val t position = res.2.2
  used : val t arena = res.2.1
  count : t.word banks = s.word banks
  routineCount : t.word routines = s.word routines
  slot : descriptorAt t i=res.1
  other : ∀ j, j≠i → descriptorAt t j=descriptorAt s j

theorem bank_source (s : Registers cap) (w : ReleaseDirectory.Wire) (i : Fin 64) (input : Input s w) :
    Option.Rel (BankChange w s i) (bankStep i s) (oneBank w (val s arena) (val s position)) := by
  rw [bankStep,field_source _ input,oneBank]
  cases h : DirectoryPosition.read w (val s position) with
  | none => exact .none
  | some p =>
    obtain ⟨c,j⟩ := p
    let a := setNat (setNat s code c) position j
    have ai : Input a w := (input.set (by decide : live≠code) _).set (by decide : live≠position) _
    obtain ⟨_,room,cfit⟩ := DirectoryPosition.read_limits _ _ _ _ h
    have small : w.length<2^32 := input.size ▸ (s.word live).isLt
    have readA : val a position=j := by simp [a,setNat,val,DirectoryFile.State.set,Nat.mod_eq_of_lt (by omega : j<2^32)]
    change Option.Rel _ ((fieldStep slots a).bind fun x => placeEffect i x) _
    rw [field_source _ ai,readA]
    simp only [bind,Option.bind_some]
    cases kread : DirectoryPosition.read w j with
    | none => exact .none
    | some p =>
      obtain ⟨k,q⟩ := p
      obtain ⟨_,endRoom,kfit⟩ := DirectoryPosition.read_limits _ _ _ _ kread
      let b := setNat (setNat a slots k) position q
      have bi : Input b w := (ai.set (by decide : live≠slots) _).set (by decide : live≠position) _
      have numbers : val b arena=val s arena ∧ val b code=c ∧ val b slots=k ∧ val b position=q ∧ b.word banks=s.word banks := by
        simp [b,a,setNat,val,DirectoryFile.State.set,arena,slots,code,position,banks,
          Nat.mod_eq_of_lt cfit,Nat.mod_eq_of_lt kfit,Nat.mod_eq_of_lt (by omega : q<2^32)]
      change Option.Rel _ (placeEffect i b) _
      change Option.Rel _ ((ReleaseDirectory.place (val b arena) (val b code) (val b slots)).map
        (fun row => putBank i b row (row.offset+row.capacity*row.stride))) ((ReleaseDirectory.place (val s arena) c k).bind
        (fun row => some (row,val s arena+k*row.stride,q)))
      rw [numbers.1,numbers.2.1,numbers.2.2.1]
      cases loc : ReleaseDirectory.place (val s arena) c k with
      | none => exact .none
      | some row =>
        obtain ⟨off,capacity,_,stride,room⟩ := place_facts _ _ _ _ loc
        have width := (ReleaseDirectory.place_ok loc).2.2.2
        let endPos := val s arena+k*row.stride
        have endEq : row.offset+row.capacity*row.stride=endPos := by simp [off,capacity,endPos]
        let out := putBank i b row endPos
        have preserved (r : Row) (rsmall : r.val<9) (sep : r≠arena) : out.word r=b.word r :=
          putBank_keeps b i row endPos r rsmall sep
        have input_ : Input out w := by
          have lim := preserved live (by decide) (by decide)
          have unchanged : out.bytes=b.bytes := rfl
          exact ⟨by simpa only [val,lim] using bi.fit,by simpa only [wire,lim,unchanged] using bi.data⟩
        have oldFields (j : Fin 64) : descriptorAt b j=descriptorAt s j := by
          simp only [b,a,descriptor_field _ _ (show position.val<9 by decide),
            descriptor_field _ _ (show code.val<9 by decide),descriptor_field _ _ (show slots.val<9 by decide)]
        simp only [Option.map_some,Option.bind_some,endEq]
        refine .some ⟨input_,?_,?_,?_,?_,?_,?_⟩
        · exact (congrArg BitVec.toNat (preserved position (by decide) (by decide))).trans numbers.2.2.2.1
        · change (BitVec.ofNat 32 endPos).toNat=endPos
          exact Nat.mod_eq_of_lt (by unfold endPos; omega)
        · exact (preserved banks (by decide) (by decide)).trans numbers.2.2.2.2
        · exact (preserved routines (by decide) (by decide)).trans (by rfl)
        · exact current b i row endPos (off ▸ (s.word arena).isLt) (capacity ▸ kfit) (by omega) (by omega) (by
            obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loc
            change c / 4096 < 2^32
            omega)
        · intro j ne; exact (different b i j row endPos ne).trans (oldFields j)

end RegScript.NanoBase.DirectoryMachine
