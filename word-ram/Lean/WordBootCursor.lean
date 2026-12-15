import WordBootFirstCell

/-! The ordinary inner-row cursor follows the actual two field entries,
not a tape of precomputed hit decisions. The row footer is separate. -/
namespace WordBootCursor
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC inst)
open PortController (loc)

def code (loop rowEnd : Nat) : List Code :=
  [.ordinary (.inc (.reg 2) (.reg 2)),
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .ordinary (.le (.reg 5) (.reg 2) rowEnd),
   .ordinary (.jump loop)]

structure Placed (pr : List Code) (base loop rowEnd : Nat) : Prop where
  point : ∀ j<7, pr.getD (base+j) (.ordinary .abort) = (code loop rowEnd).getD j (.ordinary .abort)

theorem placed (front back : List Code) (loop rowEnd : Nat) :
    Placed (front++code loop rowEnd++back) front.length loop rowEnd := by
  constructor
  intro j h
  exact WordBootCell.embedded front (code loop rowEnd) back j h

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p loop rowEnd : Nat}

def write (s : State b f) (r z : Nat) : State b f :=
  {s with ix := ParityMachine.put s.ix (idx b r) (idx b z)}

def bump (s : State b f) (r : Nat) : State b f := write s r (labelAt s (.reg r)+1)

theorem write_other (σ : State b f) {a j : Nat} (z : Nat)
    (sa : Small b a) (sj : Small b j) (ne : j≠a) :
      labelAt (write σ a z) (.reg j) = labelAt σ (.reg j) := by
  have h : idx b j ≠ idx b a := by
    intro e
    exact ne (by simpa only [idx_eq sa,idx_eq sj] using congrArg Fin.val e)
  simp [labelAt,socket,write,ParityMachine.put,h]

theorem write_read (σ : State b f) (a : Nat) {z : Nat} (h : Small b z) :
    labelAt (write σ a z) (.reg a) = z := by
  simp [labelAt,socket,write,ParityMachine.put,idx_eq h]

theorem bump_other (σ : State b f) {a j : Nat}
    (sa : Small b a) (sj : Small b j) (ne : j≠a) :
    labelAt (bump σ a) (.reg j) = labelAt σ (.reg j) :=
  write_other _ _ sa sj ne

theorem bump_read (σ : State b f) (r : Nat) (h : Small b (labelAt σ (.reg r)+1)) :
    labelAt (bump σ r) (.reg r) = labelAt σ (.reg r)+1 := write_read σ r h

theorem addAt {pc r : Nat} (room : Small b pc)
    (entry : pr.getD pc (.ordinary .abort) = .ordinary (.inc (.reg r) (.reg r))) :
    Tick C I pr (atPC σ H pc) (.step (atPC (bump σ r) H (pc+1))) 1 := by
  apply inst room entry (R:=.step _)
  unfold dispatch si socket next go bump write labelAt
  simp only [idx_eq room]
  rfl

def bumpAll (σ : State b f) := bump (bump (bump (bump (bump σ 2) 11) 11) 12) 12

theorem prefix5 (L : Placed pr p loop rowEnd) (room : Small b (p+6)) :
    Run C I pr (atPC σ H p) (.step (atPC (bumpAll σ) H (p+5))) 5 := by
  have h : ∀ j≤6, Small b (p+j) := fun _ hj => room.down (by omega)
  have t0 := addAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=2)
    (show Small b p from room.down (by omega)) (L.point 0 (by decide))
  have t1 := addAt (C:=C) (I:=I) (σ:=bump σ 2) (H:=H) (r:=11)
    (h 1 (by decide)) (L.point 1 (by decide))
  have t2 := addAt (C:=C) (I:=I) (σ:=bump (bump σ 2) 11) (H:=H) (r:=11)
    (h 2 (by decide)) (L.point 2 (by decide))
  have t3 := addAt (C:=C) (I:=I) (σ:=bump (bump (bump σ 2) 11) 11) (H:=H) (r:=12)
    (h 3 (by decide)) (L.point 3 (by decide))
  have t4 := addAt (C:=C) (I:=I) (σ:=bump (bump (bump (bump σ 2) 11) 11) 12) (H:=H) (r:=12)
    (h 4 (by decide)) (L.point 4 (by decide))
  exact .more t0 (.more t1 (.more t2 (.more t3 (.one t4))))

structure FitsCursor (σ : State b f) : Prop where
  names : Small b 12
  nextLine : Small b (labelAt σ (.reg 2)+1)
  nextLeft : Small b (labelAt σ (.reg 11)+2)
  nextRight : Small b (labelAt σ (.reg 12)+2)

theorem nextRegs (σ : State b f) (h : FitsCursor σ) :
    labelAt (bumpAll σ) (.reg 2)=labelAt σ (.reg 2)+1 ∧
    labelAt (bumpAll σ) (.reg 11)=labelAt σ (.reg 11)+2 ∧
    labelAt (bumpAll σ) (.reg 12)=labelAt σ (.reg 12)+2 := by
  have s (i : Nat) (h' : i≤12) : Small b i := h.names.down h'
  have keep (t : State b f) (a j : Nat) (ha : a≤12) (hj : j≤12) (neq : j≠a) :
      labelAt (bump t a) (.reg j) = labelAt t (.reg j) :=
    bump_other _ (s _ ha) (s _ hj) neq
  have left (w : State b f) (r : Nat) (safe : Small b (labelAt w (.reg r)+2)) :
      labelAt (bump (bump w r) r) (.reg r) = labelAt w (.reg r)+2 := by
    have one := bump_read w r (safe.down (by omega))
    have two := bump_read (bump w r) r (by rw [one]; exact safe)
    exact two.trans (by rw [one])
  unfold bumpAll
  have L : labelAt (bump (bump (bump σ 2) 11) 11) (.reg 11) = labelAt σ (.reg 11)+2 := by
    rw [left _ _ (by simpa only [keep σ 2 11 (by decide) (by decide) (by decide)] using h.nextLeft)]
    rw [keep σ 2 11 (by decide) (by decide) (by decide)]
  have rkeep : labelAt (bump (bump (bump σ 2) 11) 11) (.reg 12) = labelAt σ (.reg 12) := by
    rw [keep _ 11 12 (by decide) (by decide) (by decide),keep _ 11 12 (by decide) (by decide) (by decide),
      keep _ 2 12 (by decide) (by decide) (by decide)]
  refine ⟨?_,?_,?_⟩
  · rw [keep _ 12 2 (by decide) (by decide) (by decide),keep _ 12 2 (by decide) (by decide) (by decide),
      keep _ 11 2 (by decide) (by decide) (by decide),keep _ 11 2 (by decide) (by decide) (by decide),
      bump_read σ 2 h.nextLine]
  · rw [keep _ 12 11 (by decide) (by decide) (by decide),keep _ 12 11 (by decide) (by decide) (by decide),L]
  · rw [left _ _ (by rw [rkeep]; exact h.nextRight),rkeep]

theorem otherReg (σ : State b f) (w : Small b 12) {j : Nat} (hj : j≤12)
    (h2 : j≠2) (h11 : j≠11) (h12 : j≠12) :
      labelAt (bumpAll σ) (.reg j)=labelAt σ (.reg j) := by
  unfold bumpAll
  have s (i : Nat) (h' : i≤12) : Small b i := w.down h'
  rw [bump_other _ w (s _ hj) h12,bump_other _ w (s _ hj) h12,
    bump_other _ (s 11 (by decide)) (s _ hj) h11,bump_other _ (s 11 (by decide)) (s _ hj) h11,
    bump_other _ (s 2 (by decide)) (s _ hj) h2]

theorem advance (layout : Placed pr p loop rowEnd) (room : Small b (p+6)) (h : FitsCursor σ) :
    ∃ q, Run C I pr (atPC σ H p)
      (.step (atPC (bumpAll σ) H
        (if labelAt σ (.reg 5) ≤ labelAt σ (.reg 2)+1 then rowEnd else loop))) q ∧ q≤7 := by
  have pre := prefix5 (C:=C) (I:=I) (σ:=σ) (H:=H) layout room
  have test := WordBootAuxCPU.leAt (C:=C) (I:=I) (σ:=bumpAll σ) (H:=H)
    (a:=5) (c:=2) (dest:=rowEnd) (room.down (show p+5≤p+6 by omega)) (layout.point 5 (by decide))
  rw [otherReg _ h.names (j:=5) (by decide) (by decide) (by decide) (by decide), (nextRegs σ h).1] at test
  by_cases c : labelAt σ (.reg 5) ≤ labelAt σ (.reg 2)+1
  · rw [ite_eq_left c] at test ⊢
    exact ⟨6,pre.append (.one test),by decide⟩
  · rw [ite_eq_right c] at test ⊢
    have jump := WordBootAuxCPU.jumpAt (C:=C) (I:=I) (σ:=bumpAll σ) (H:=H)
      room (layout.point 6 (by decide))
    exact ⟨7,pre.append (.more test (.one jump)),by decide⟩

#print axioms advance
#print axioms nextRegs
end WordBootCursor
