import PortChartCopyProjection

/-! Distinct gates on the same original matched edge are nested.
For a gate j, exactly as many predecessor rows as columns lie below
its threshold.  Separation of columns by these *balanced* binary
tests proves full support uniqueness without any determinant sign
or characteristic assumption. -/
namespace PortChart.Copies
open Lean.Grind ParityNonzero ParityCopies ParityAcyclic
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M : Nat→Nat→F} {R C T : List Nat}
  {m f g : Nat→Nat} {i j k x y : Nat}

section
variable (c : ParityCopies.Copies M R C T m)
def low (j k : Nat) := decide (k∈T ∧ c.src k=c.src j ∧ c.U j k=true)
def high (back : Nat→Nat) (j i : Nat) :=
  decide (srcR c back i=c.src j ∧ (i∈R ∨ (back i≠j ∧ c.U j (back i)=true)))

theorem lowSelf (h : j∈T) : low c j j=true := decide_eq_true ⟨h,rfl,(c.newPair j h).1⟩

theorem lower (h : j∈T) (b : low c j k=true) : leSide c.U k j := by
  obtain ⟨hk,e,t⟩ := _root_.of_decide_eq_true b
  by_cases eq : j=k
  · subst k;exact fun _ v=>v
  rcases c.comparable k hk j h e with s|s
  · exact s
  exact False.elim (Bool.false_ne_true ((marker c _ _ h hk eq s).2.symm.trans t))

theorem separate (h : j∈T) (b : low c j k=true) (e : low c k j=true) : j=k := by
  obtain ⟨hk,_,t⟩ := _root_.of_decide_eq_true b
  exact Classical.byContradiction (fun ne=>
    Bool.false_ne_true ((marker c _ _ h hk ne (lower c hk e)).2.symm.trans t))

end
variable {c : ParityCopies.Copies M R C T m} {back : Nat→Nat}
  (d : Labelled c back)
include d

theorem Labelled.balance (p : Pair M R C m) (hj : j∈T) :
    ((rows c).map (high c back j)).Perm ((C++T).map (low c j)) := by
  have dn:=List.nodup_append.mp d.nd
  have dx:= (List.nodup_append.mp dn.1).1
  have dy:= (List.nodup_append.mp dn.2.1).2.1
  have e := paired d.oldNd p
  have so := c.start _ hj
  rw [rows,List.map_append,List.map_append,List.map_map]
  refine List.Perm.trans ?_ (((e.map (low c j)).append_right _).symm)
  rw [List.map_map]
  apply swapOne dx dy so hj
  · intro y hy ne
    have no := d.notT (p.row y hy).1
    simp [high,low,srcR,hy,ne,no]
  · intro k hk ne
    have no := d.notR hk
    simp only [Function.comp_apply,high,d.copyR hk,d.left _ hk,low,no,hk,ne,
      true_and,false_or,ne_eq,not_false_eq_true]
  · simp [high,srcR,so,lowSelf c hj]
  · have no := d.notT (p.row _ so).1
    have nr := d.notR hj
    simp [high,low,no,nr,d.left _ hj]

theorem Labelled.predecessor (one : Only M R C m)
    (pair : Pair M (rows c) (C++T) f) (hi : i∈rows c) (hj : j∈T)
    (below : low c j (f i)=true) : high c back j i=true := by
  have sub := lower c hj below
  obtain ⟨hy,eq,_⟩:=_root_.of_decide_eq_true below
  have e := (d.projected one pair hi).symm
  rw [srcC,ite_eq_left hy] at e
  refine decide_eq_true ⟨e.trans eq,?_⟩
  rcases List.mem_append.mp hi with old|new
  · exact .inl old
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp new
  rw [d.left _ hk]
  rw [d.copyR hk] at e
  have nz := (pair.row _ (List.mem_append_right R
    (show c.row k∈T.map c.row from List.mem_map.mpr ⟨k,hk,rfl⟩))).2.2
  have diff : k≠f (c.row k) := fun u=>nz (by rw [←u];exact c.zero _ hk)
  have bad : ¬leSide c.U (f (c.row k)) k :=
    fun l=>nz (later_zero c _ _ hk hy diff l)
  have ord := (c.comparable _ hk _ hy e).resolve_right bad
  exact .inr ⟨fun z=>bad (z.symm ▸ sub),sub _ (ord _ (c.newPair _ hk).1)⟩

theorem Labelled.passes (one : Only M R C m)
    (pair : Pair M (rows c) (C++T) f) (hi : i∈rows c) (hj : j∈T) :
    low c j (f i)=true ↔ high c back j i=true := by
  have bal := (d.balance one.1 hj).trans ((paired d.nd pair).map (low c j))
  rw [List.map_map] at bal
  have sub : ∀x∈rows c, (low c j ∘ f) x=true → high c back j x=true :=
    fun _ m=>d.predecessor one pair m hj
  exact ⟨sub i hi,saturated sub bal.symm hi⟩

theorem Labelled.agree (one : Only M R C m)
    (a : Pair M (rows c) (C++T) f) (b : Pair M (rows c) (C++T) g)
    (hi : i∈rows c) : f i=g i := by
  have same (j : Nat) (hj : j∈T) : low c j (f i)=true ↔ low c j (g i)=true :=
    (d.passes one a hi hj).trans (d.passes one b hi hj).symm
  by_cases old : f i∈C
  · have other : g i∈C := by
      rcases List.mem_append.mp (b.row i hi).1 with h|h
      · exact h
      have z := (same _ h).mpr (lowSelf c h)
      exact False.elim (d.notT old (_root_.of_decide_eq_true z).1)
    have eq := (d.projected one a hi).trans (d.projected one b hi).symm
    rw [srcC,srcC,ite_eq_right (d.notT old),ite_eq_right (d.notT other)] at eq
    exact (one.1.col _ old).2.symm.trans ((congrArg m eq).trans (one.1.col _ other).2)
  have hf := (List.mem_append.mp (a.row _ hi).1).resolve_left old
  have on := (same _ hf).mp (lowSelf c hf)
  have hg := (_root_.of_decide_eq_true on).1
  exact separate c hf on ((same _ hg).mpr (lowSelf c hg))

#print axioms lowSelf
#print axioms lower
#print axioms separate
#print axioms Labelled.balance
#print axioms Labelled.predecessor
#print axioms Labelled.passes
#print axioms Labelled.agree
end PortChart.Copies
