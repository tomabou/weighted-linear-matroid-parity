import ParityShieldPass
import ParityRound

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-! A static boundary condition at old gates. No condition on newly
formed entries, matched edges of the enlarged matrix or intermediate prices. -/
namespace ParityShieldCarry
open Lean.Grind ParityPeelPass ParityPeelMixed ParityInsertAug ParityRank ParityInstall
  ParityShieldPass ParityBud ParityAugPrice
variable {V F P : Type} [Field F] [IntModule P]
  {X C Y T W : List V} {M G : V → V → F} {Q : V → V → P} {h u : V → P}
  {p : Gate V} {ps : List (Gate V)} {a : Tags V} {m : V → V}

/-- On the old board, the only interior vertices requiring an
exterior zero test are those at zero slack to the bud. The bud itself
is included among the exterior coordinates. -/
def Guard (M : V → V → F) (X C : List V) (Q : V → V → P) (h : V → P) (p : Gate V) :=
  (p.tipRow = true → ∀ i ∈ X, useR p i → Q i p.col = h i + h p.col →
    ∀ j ∈ C, ¬inside p j → M i j = 0) ∧
  (p.tipRow = false → ∀ j ∈ C, useC p j → Q p.row j = h p.row + h j →
    ∀ i ∈ X, ¬inside p i → M i j = 0)

variable [DecidableEq V]
theorem copied (s : Schedule X C m a ps)
    (off : ∀ q ∈ ps, Before p q ∧ ¬inside p (a.src q.row) ∧
      m (a.src q.row) ∈ C ∧ ¬inside p (m (a.src q.row)))
    (pr : p.row ∈ X) (pc : p.col ∈ C)
    (g : Guard M X C Q h p) (same : ∀ i ∈ X++C, u i = h i) :
    Guard (build a m M ps) (X++ps.map Gate.col) (C++ps.map Gate.row) Q u p := by
  have eq (i : V) (hi : i ∈ X) (j : V) (hj : j ∈ C) : build a m M ps i j = M i j :=
    ParityInstall.keep _ _ _ _ _ (fun q hq e => s.rows _ hq (e ▸ hi))
      (fun q hq e => s.cols _ hq (e ▸ hj))
  constructor
  · intro r i hi use tight j hj out
    have ix : i ∈ X := by
      rcases List.mem_append.mp hi with t|t
      · exact t
      · obtain ⟨q,hq,e⟩ := List.mem_map.mp t
        exact False.elim ((off _ hq).1.outC (e.symm ▸ (use.1.trans r.symm : inside p i)))
    rw [same i (List.mem_append.mpr (.inl ix)),same _ (List.mem_append.mpr (.inr pc))] at tight
    have z := g.1 r _ ix use tight
    rcases List.mem_append.mp hj with t|t
    · exact (eq _ ix _ t).trans (z _ t out)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp t
      obtain ⟨_,_,yc,yo⟩ := off _ hq
      have col := ParityInstall.column (M:=M) s yc hq ix
      unfold FC at col
      rw [col,eq _ ix _ yc,z _ yc yo]
      simp
  · intro r j hj use tight i hi out
    have jc : j ∈ C := by
      rcases List.mem_append.mp hj with t|t
      · exact t
      · obtain ⟨q,hq,e⟩ := List.mem_map.mp t
        exact False.elim ((off _ hq).1.outR (e.symm ▸ (use.1.trans r.symm : inside p j)))
    rw [same _ (List.mem_append.mpr (.inl pr)),same j (List.mem_append.mpr (.inr jc))] at tight
    have z := g.2 r _ jc use tight
    rcases List.mem_append.mp hi with t|t
    · exact (eq _ t _ jc).trans (z _ t out)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp t
      have x := s.fromRow _ hq
      have row := ParityInstall.line (M:=M) s hq jc
      unfold FR at row
      rw [row,eq _ x _ jc,z _ x (off _ hq).2.1]
      simp

theorem retained (prod : Product X Y T M G) (ny : Y.Nodup)
    (reg : Free (column X M) X Y) (cut : W ⊆ Y)
    (right : ∀ j ∈ Y++T, j ∉ X → j ∈ C)
    (pr : p.row ∈ X) (rw' : p.row ∈ W) (pc : p.col ∉ X) (pt : p.col ∈ T)
    (post : ∀ j ∈ T, j ∉ Y)
    (away : Away p X Y) (sec : Secure M p) (g : Guard M X C Q h p) :
    Quiet (pad W T G) Q (ParityPivotDual.col X h) p := by
  refine ⟨secure_after prod ny reg cut pr rw' pc (post _ pt) pt sec away,?_,?_⟩
  · intro side i use tight j out
    have ini : inside p i := use.1.trans side.symm
    rw [pad]
    split
    · next both =>
      have iy := cut both.1
      have ix : i ∈ X := Classical.byContradiction (fun n => away.2 i iy n ini)
      simp only [ParityPivotDual.col,if_pos ix,if_neg pc] at tight
      have z := g.1 side _ ix use (by grind)
      rw [row_retained prod ny ix iy (fun y hy n =>
        z y (right _ (List.mem_append.mpr (.inl hy)) n) (away.2 y hy n)) both.2,ParityInsertAug.column]
      split
      · next ji => exact if_neg (fun e : j = i => out (e.symm ▸ ini))
      · next ji => exact z _ (right _ (List.mem_append.mpr (.inr both.2)) ji) out
    · rfl
  · intro side j use tight i out
    have inj : inside p j := use.1.trans side.symm
    rw [pad]
    split
    · next both =>
      have jx : j ∉ X := fun e => away.1 _ e (post _ both.2) inj
      have jc := right _ (List.mem_append.mpr (.inr both.2)) jx
      simp only [ParityPivotDual.col,if_pos pr,if_neg jx] at tight
      have z := g.2 side _ jc use (by grind)
      rw [col_retained prod ny reg both.2 jx (fun x hx n => z x hx (away.1 x hx n)) (cut both.1)]
      split
      · next ix => exact z _ ix out
      · rfl
    · rfl

#print axioms copied
#print axioms retained
end ParityShieldCarry
