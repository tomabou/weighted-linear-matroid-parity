import PortChartRackFrame

/-! A strict test for the proposed ungauged restart. If two separate
interior coordinates of one top cut both have live exterior incidence,
their auxiliary heights must differ. This is a necessary condition for
Dormant, not an impossibility claim about restart after local repair. -/
namespace PortChart.Exit.Reopen
open Lean.Grind ParityCode ParityPrice ParityRoute ForestChain
open ForestLine.Executable (Shelf)
open ForestLine (Touch)
open SinglePortStart PortController
variable {F P : Type} [Field F] [IntModule P] [LE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {g : ForestLine.Executable.Shelf F} {w : Books P}
  {i j x y k : Nat} {xs : Nat→List Nat}

theorem Dormant.separate (a : Dormant sc u g w xs) (top : Top w k)
    (hi : i∈xs k) (hj : j∈xs k) (eq : (H w i).aux=(H w j).aux) :
    i=j := by
  obtain ⟨n,live,_,price⟩ := a.localPrice k top
  have li := (live _).mpr hi
  have lj := (live _).mpr hj
  have fi := n.good _ li
  have fj := n.good _ lj
  have e : ParityRoute.code (n.tag i) (List.range (grand u))=ParityRoute.code (n.tag j) (List.range (grand u)) := by
    apply ParityPriceDigits.inject sc
    rw [←price _ li,←price _ lj]
    change ((H w i).aux - _)+((H w i).aux - _) = ((H w j).aux - _)+((H w j).aux - _)
    rw [eq]
  apply n.sep i j li lj
  intro d
  by_cases b : d∈List.range (grand u)
  · have := ParityRoute.recover fi.small fj.small fi.small fi.small _ (by rw [e]) d b
    omega
  · have zi : n.tag i d=0 := Classical.byContradiction (fun ne=>b (fi.used d ne).2.1)
    have zj : n.tag j d=0 := Classical.byContradiction (fun ne=>b (fj.used d ne).2.1)
    exact zi.trans zj.symm

theorem Dormant.normalUnique (a : Dormant sc u g w xs) (top : Top w k)
    (mi : w.sets k i=true) (nx : cabin w k x=false) (ix : Touch g.M i x)
    (mj : w.sets k j=true) (ny : cabin w k y=false) (jy : Touch g.M j y)
    (eq : (H w i).aux=(H w j).aux) : i=j :=
  a.separate top (a.cover k top _ _ mi nx ix) (a.cover k top _ _ mj ny jy) eq

/-- Suffices to supply individual bounded subset-sums and pairwise
height separation; the code witnesses are not part of the algorithm. -/
theorem Dormant.ofSignatures
    (inner : ∀ k, Top w k → ∀ i∈xs k,w.sets k i=true)
    (occupied : ∀ k, Top w k → ∃ i,i∈xs k)
    (cover : ∀ k, Top w k → ∀ i j,w.sets k i=true → cabin w k j=false →
      Touch g.M i j → i∈xs k)
    (distinct : ∀ k, Top w k → ∀ i∈xs k,∀ j∈xs k,(H w i).aux=(H w j).aux → i=j)
    (sig : ∀ k, Top w k → ∀ i∈xs k, ∃ f,
      Good (List.range (grand u)) (ForestLine.coeff g.B) (region u w k) f ∧
      ParityPriceRead.Enc sc (H w i - -H w (bud w k)) (ParityRoute.code f (List.range (grand u)))) :
    Dormant sc u g w xs := by
  classical
  refine ⟨inner,occupied,cover,?_⟩
  intro k top
  let tag := fun i => if m : i∈xs k then Classical.choose (sig k top i m) else fun _=>0
  have data (i : Nat) (m : i∈xs k) :
      Good (List.range (grand u)) (ForestLine.coeff g.B) (region u w k) (tag i) ∧
      ParityPriceRead.Enc sc (H w i - -H w (bud w k)) (ParityRoute.code (tag i) (List.range (grand u))) := by
    dsimp only [tag]
    rw [dite_eq_left m]
    exact Classical.choose_spec (sig k top i m)
  have sep (i j : Nat) (hi : i∈xs k) (hj : j∈xs k) (e : ∀ d,tag i d=tag j d) : i=j := by
    have p := (data i hi).2
    have q := (data j hj).2
    unfold ParityPriceRead.Enc at p q
    rw [funext e,←q] at p
    change (H w i).aux - _ + ((H w i).aux - _) = (H w j).aux - _ + ((H w j).aux - _) at p
    apply distinct k top _ hi _ hj
    grind
  refine ⟨⟨fun i => i∈xs k,tag,fun i m=>(data i m).1.foot,sep⟩,fun _=>Iff.rfl,
    fun i m=>(data i m).1,fun i m=>(data i m).2⟩

#print axioms Dormant.separate
#print axioms Dormant.normalUnique
#print axioms Dormant.ofSignatures
end PortChart.Exit.Reopen
