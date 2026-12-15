import WordBootRow

/-! Ordinary bounded cursor loop for the two launch-coordinate holes
per rank unit at the end of each padded first-search row. -/
namespace WordBootFooter
open Lean.Grind WordRAM WordRAM.Native WordRAM.Ordinary ParityCode
open WordBootAuxCPU (atPC leAt jumpAt)
open WordBootCursor (bump bump_read bump_other addAt)

def code (p done : Nat) : List Code :=
  [.ordinary (.le (.reg 6) (.reg 8) done),
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 11) (.reg 11)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .ordinary (.inc (.reg 12) (.reg 12)),
   .ordinary (.inc (.reg 8) (.reg 8)),
   .ordinary (.jump p)]

structure Placed (pr : List Code) (base done : Nat) : Prop where
  point : ∀ j<7, pr.getD (base+j) (.ordinary .abort) = (code base done).getD j (.ordinary .abort)

theorem placed (front back : List Code) (done : Nat) :
    Placed (front++code front.length done++back) front.length done := by
  constructor
  intro j h
  exact WordBootCell.embedded front (code front.length done) back j h

variable {b f : Nat} {F : Type} [Field F] [DecidableEq F]
  {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b}
  {pr : List Code} {p done : Nat}

def bump5 (σ : State b f) := bump (bump (bump (bump (bump σ 11) 11) 12) 12) 8

theorem again (L : Placed pr p done) (room : Small b (p+6)) :
    Run C I pr (atPC σ H (p+1)) (.step (atPC (bump5 σ) H p)) 6 := by
  have atSmall : ∀ j≤6, Small b (p+j) := fun _ hj => room.down (by omega)
  have t1 := addAt (C:=C) (I:=I) (σ:=σ) (H:=H) (r:=11)
    (atSmall 1 (by decide)) (L.point 1 (by decide))
  have t2 := addAt (C:=C) (I:=I) (σ:=bump σ 11) (H:=H) (r:=11)
    (atSmall 2 (by decide)) (L.point 2 (by decide))
  have t3 := addAt (C:=C) (I:=I) (σ:=bump (bump σ 11) 11) (H:=H) (r:=12)
    (atSmall 3 (by decide)) (L.point 3 (by decide))
  have t4 := addAt (C:=C) (I:=I) (σ:=bump (bump (bump σ 11) 11) 12) (H:=H) (r:=12)
    (atSmall 4 (by decide)) (L.point 4 (by decide))
  have t5 := addAt (C:=C) (I:=I) (σ:=bump (bump (bump (bump σ 11) 11) 12) 12) (H:=H) (r:=8)
    (atSmall 5 (by decide)) (L.point 5 (by decide))
  have t6 := jumpAt (C:=C) (I:=I) (σ:=bump5 σ) (H:=H) room (L.point 6 (by decide))
  exact .more t1 (.more t2 (.more t3 (.more t4 (.more t5 (.one t6)))))

structure FitsNext (σ : State b f) : Prop where
  names : Small b 12
  index : Small b (labelAt σ (.reg 8)+1)
  left : Small b (labelAt σ (.reg 11)+2)
  right : Small b (labelAt σ (.reg 12)+2)

theorem other (σ : State b f) (w : Small b 12) {r : Nat} (hr : Small b r)
    (n8 : r≠8) (n11 : r≠11) (n12 : r≠12) :
    labelAt (bump5 σ) (.reg r)=labelAt σ (.reg r) := by
  unfold bump5
  rw [bump_other _ (w.down (by decide : 8≤12)) hr n8,
    bump_other _ w hr n12,bump_other _ w hr n12,
    bump_other _ (w.down (by decide : 11≤12)) hr n11,bump_other _ (w.down (by decide : 11≤12)) hr n11]

theorem registers (σ : State b f) (h : FitsNext σ) :
    labelAt (bump5 σ) (.reg 8)=labelAt σ (.reg 8)+1 ∧
    labelAt (bump5 σ) (.reg 11)=labelAt σ (.reg 11)+2 ∧
    labelAt (bump5 σ) (.reg 12)=labelAt σ (.reg 12)+2 := by
  have w : ∀ i≤12, Small b i := fun _ hi => h.names.down hi
  have keep (s : State b f) (a r : Nat) (ha : a≤12) (hr : r≤12) (neq : r≠a) :
      labelAt (bump s a) (.reg r) = labelAt s (.reg r) := bump_other _ (w _ ha) (w _ hr) neq
  have two (s : State b f) (r : Nat) (safe : Small b (labelAt s (.reg r)+2)) :
      labelAt (bump (bump s r) r) (.reg r) = labelAt s (.reg r)+2 := by
    have t := bump_read s r (safe.down (by omega))
    exact (bump_read (bump s r) r (by rw [t]; exact safe)).trans (by rw [t])
  let L := bump (bump σ 11) 11
  let R := bump (bump L 12) 12
  have e11 : labelAt L (.reg 11)=labelAt σ (.reg 11)+2 := two σ 11 h.left
  have e12L : labelAt L (.reg 12)=labelAt σ (.reg 12) := by
    unfold L; rw [keep _ 11 12 (by decide) (by decide) (by decide),
      keep _ 11 12 (by decide) (by decide) (by decide)]
  have e12 : labelAt R (.reg 12)=labelAt σ (.reg 12)+2 := by
    unfold R; rw [two L 12 (by rw [e12L]; exact h.right),e12L]
  have e8 : labelAt R (.reg 8)=labelAt σ (.reg 8) := by
    unfold R L
    rw [keep _ 12 8 (by decide) (by decide) (by decide),keep _ 12 8 (by decide) (by decide) (by decide),
      keep _ 11 8 (by decide) (by decide) (by decide),keep _ 11 8 (by decide) (by decide) (by decide)]
  change labelAt (bump R 8) (.reg 8)=_ ∧ labelAt (bump R 8) (.reg 11)=_ ∧
    labelAt (bump R 8) (.reg 12)=_
  refine ⟨?_,?_,?_⟩
  · rw [bump_read R 8 (by rw [e8]; exact h.index),e8]
  · rw [keep _ 8 11 (by decide) (by decide) (by decide)]
    unfold R
    rw [keep _ 12 11 (by decide) (by decide) (by decide),
      keep _ 12 11 (by decide) (by decide) (by decide),e11]
  · rw [keep _ 8 12 (by decide) (by decide) (by decide),e12]

theorem skip (L : Placed pr p done) (room : Small b (p+6)) (regs : Small b 12)
    {m t : Nat} (total : labelAt σ (.reg 6)=m) (cursor : labelAt σ (.reg 8)=t)
    (pos : t≤m) (cap : Small b m)
    (left : Small b (labelAt σ (.reg 11)+2*(m-t)))
    (right : Small b (labelAt σ (.reg 12)+2*(m-t))) :
    ∃ (z : State b f) (fee : Nat), Run C I pr (atPC σ H p) (.step (atPC z H done)) fee ∧
      fee≤7*(m-t)+1 ∧ z.data=σ.data ∧ z.out=σ.out ∧
      labelAt z (.reg 8)=m ∧
      labelAt z (.reg 11)=labelAt σ (.reg 11)+2*(m-t) ∧
      labelAt z (.reg 12)=labelAt σ (.reg 12)+2*(m-t) ∧
      (∀ j, Small b j → j≠8 → j≠11 → j≠12 → labelAt z (.reg j)=labelAt σ (.reg j)) := by
  let fuel := m-t
  have eq : fuel=m-t := rfl
  clear_value fuel
  induction fuel generalizing σ t with
  | zero =>
    have e : m=t := by omega
    have control := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=6) (c:=8) (dest:=done)
      (show Small b p from room.down (by omega)) (L.point 0 (by decide))
    rw [total,cursor,ite_eq_left (by omega : m≤t)] at control
    exact ⟨σ,1,.one control,by omega,rfl,rfl,by omega,by omega,by omega,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have control := leAt (C:=C) (I:=I) (σ:=σ) (H:=H) (a:=6) (c:=8) (dest:=done)
      (show Small b p from room.down (by omega)) (L.point 0 (by decide))
    rw [total,cursor,ite_eq_right (by omega : ¬m≤t)] at control
    have h : FitsNext σ := ⟨regs,cap.down (by rw [cursor]; omega),left.down (by omega),right.down (by omega)⟩
    obtain ⟨j,l,r⟩ := registers σ h
    have keep := other σ regs (r:=6) (regs.down (by decide)) (by decide) (by decide) (by decide)
    have a := again (C:=C) (I:=I) (σ:=σ) (H:=H) L room
    obtain ⟨z,fee,tail,lim,same,outEq,endT,endL,endR,stay⟩ :=
      ih (σ:=bump5 σ) (t:=t+1) (keep.trans total) (j.trans (by rw [cursor]))
        (by omega) (by rwa [l,show labelAt σ (.reg 11)+2+2*(m-(t+1))=labelAt σ (.reg 11)+2*(m-t) by omega])
        (by rwa [r,show labelAt σ (.reg 12)+2+2*(m-(t+1))=labelAt σ (.reg 12)+2*(m-t) by omega]) (by omega)
    refine ⟨z,1+(6+fee),.more control (a.append tail),by omega,same,outEq,endT,?_,?_,?_⟩
    · rw [endL,l]; omega
    · rw [endR,r]; omega
    · intro j hj e8 e11 e12
      exact (stay j hj e8 e11 e12).trans (other σ regs hj e8 e11 e12)

#print axioms skip
end WordBootFooter
