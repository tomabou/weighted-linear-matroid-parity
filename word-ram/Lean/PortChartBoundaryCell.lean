import PortChartBoundaryTables

/-! The exact value of two arbitrary copy locations depends only on
their two masks, including adjacent gates with the same old source. -/
namespace PortChart.Boundary
open Lean.Grind ParityPeelPass ParityInstall
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] {M : Nat→Nat→F} {R C : List Nat} {m : Nat→Nat}
  {ys : List (Gate Nat)} {p q : Gate Nat} {a : Tags Nat} {x y : Nat}

theorem outEq (p : Gate Nat) (hx : ¬inside p x) (hy : ¬inside p y) :
    p.mark x=p.mark y := by
  unfold inside at hx hy
  cases e : p.tipRow <;> simp [e] at hx hy <;> rw [hx,hy]

theorem leftMask (b : Before p q) (yes : q.mark p.col=true) (off : q.mark y=false) :
    p.mark y=p.mark q.row := by
  apply outEq _ _ b.outR
  intro h
  have e:=b.same p.col y (.inr (.inr rfl)) (.inl h)
  rw [yes,off] at e
  contradiction

theorem rightMask (b : Before q p) (yes : p.mark q.row=false) (off : p.mark x=true) :
    q.mark x=q.mark p.col := by
  apply outEq _ _ b.outC
  intro h
  have e:=b.same q.row x (.inr (.inl rfl)) (.inl h)
  rw [yes,off] at e
  contradiction

theorem betweenOrdered (s : Schedule R C m a ys) (M : Nat→Nat→F)
    (hp : p∈ys) (hq : q∈ys) (dest : m (a.src q.row)∈C) :
    p=q ∨ Before p q ∧ FC a m (build a m M ys) q p.col ∨
      Before q p ∧ FR a (build a m M ys) p q.row := by
  induction ys generalizing M with
  | nil => contradiction
  | cons t l ih =>
    rcases List.mem_cons.mp hp with h|h <;> rcases List.mem_cons.mp hq with k|k
    · exact .inl (h.trans k.symm)
    · subst t
      exact .inr (.inl ⟨(List.pairwise_cons.mp s.order).1 _ k,
        ParityInstall.column (M:=write a m M p) (advance s)
        (List.mem_cons_of_mem _ dest) k List.mem_cons_self⟩)
    · subst t
      exact .inr (.inr ⟨(List.pairwise_cons.mp s.order).1 _ h,
        line (M:=write a m M q) (advance s) h List.mem_cons_self⟩)
    exact ih (shorten s) (write a m M t) h k

theorem joint (s : Schedule R C m a ys) (M : Nat→Nat→F)
    (hp : p∈ys) (hq : q∈ys) (dest : m (a.src q.row)∈C) :
    build a m M ys p.col q.row =
      if p.mark q.row=false ∧ q.mark p.col=true then M (a.src p.row) (m (a.src q.row))
      else 0 := by
  have base := (ParityInstall.same s M _ (s.fromRow _ hp) _ dest).symm
  rcases betweenOrdered s M hp hq dest with rfl|⟨b,e⟩|⟨b,e⟩
  · rw [corner s M hp]
    simp [p.mr]
  · unfold FC at e
    rw [e,line (M:=M) s hp dest,base]
    cases x:q.mark p.col
    · simp
    rw [leftMask b x (s.cross _ hq).2]
    cases p.mark q.row <;> simp
  unfold FR at e
  rw [e,ParityInstall.column (M:=M) s dest hq (s.fromRow _ hp),base]
  cases x:p.mark q.row
  · rw [rightMask b x (s.cross _ hp).1]
    cases q.mark p.col <;> simp
  simp

#print axioms outEq
#print axioms leftMask
#print axioms rightMask
#print axioms betweenOrdered
#print axioms joint
end PortChart.Boundary
