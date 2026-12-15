import PortCountRank

/-! The risk list is a proof-only potential. It records a plus port
whose present parent can still meet it. During a positive movement both
prices decrease. After a forward projection no current parent contact
at equality is left; in particular the projected port drops forever
until an actual partition edit. -/
namespace PortChart.Exit.Potential
open Lean.Grind ParityCode ParityPrice ParityGuard
open ForestLine (Touch)
open ForestLine.Executable
open scoped Classical

variable {F P : Type} [Field F] [IntModule P] [LE P]
  {a : Desk F P} {y r i : Nat} {δ : Lex P} {sc : Scalars P}

def possible (a : Desk F P) (i : Nat) :=
  ∃ r, a.s.g.role i=.plus ∧ a.s.prev (a.s.g.block i)=some r ∧
    (0<a.s.g.h r+a.s.g.h i ∨ (a.s.g.h r+a.s.g.h i=0 ∧ Touch a.shelf.M r i))

noncomputable def risk (a : Desk F P) :=
  a.shelf.axes.filter (fun i => decide (possible a i))

theorem mem : i∈risk a ↔ i∈a.shelf.axes ∧ possible a i := by simp [risk]

theorem riskBound (a : Desk F P) : (risk a).length≤a.shelf.axes.length :=
  List.length_filter_le _ _

theorem distinct (v : a.LiveState sc) : (risk a).Nodup :=
  v.sparse.1.filter _

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [LT P] [Std.LawfulOrderLT P] in
theorem ticking (v : a.LiveState sc) (pos : 0<δ) :
    (risk (a.bump δ)).length ≤ (risk a).length := by
  have nd : (risk (a.bump δ)).Nodup := v.sparse.1.filter _
  apply ParityForecast.distinct_cost nd
  intro i m
  obtain ⟨on,r,send,parent,could⟩ := mem.mp m
  change a.s.g.role i=.plus at send
  change a.s.prev (a.s.g.block i)=some r at parent
  have sr := (v.book.parent _ _ send parent).1
  refine mem.mpr ⟨on,r,send,parent,.inl ?_⟩
  have eq : 0≤(advance a.s.g δ).h r+(advance a.s.g δ).h i := by
    rcases could with lt | ⟨tie,_⟩
    · exact Std.le_of_lt lt
    change (advance a.s.g δ).h r+(advance a.s.g δ).h i=0 at tie
    grind
  simp only [advance,move,sr,send] at eq
  grind

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem late (v : a.LiveState sc) (calm : a.s.Calm a.shelf.M)
    (p : possible a i) :
    ∃ r, a.s.g.role i=.plus ∧ a.s.prev (a.s.g.block i)=some r ∧ 0<a.s.g.h r+a.s.g.h i := by
  obtain ⟨r,send,prev,what⟩ := p
  refine ⟨r,send,prev,?_⟩
  rcases what with lt|⟨tie,nz⟩
  · exact lt
  obtain ⟨sr,below,_⟩ := v.book.parent _ _ send prev
  have different : a.s.g.block r ≠ a.s.g.block i := by
    intro eq
    rw [eq] at below
    exact Nat.lt_irrefl _ below
  exact False.elim (calm r i sr send different tie nz)

theorem clearing (v : a.LiveState sc) (side : a.Oriented) (p : a.Direct y r) :
    (risk (a.scrub y r)).length < (risk a).length := by
  have q := Desk.scrubbed v side p
  have calm := Desk.scrubCalm v side p
  apply ParityFrontier.strict (distinct q)
  · intro i m
    obtain ⟨on,h⟩ := mem.mp m
    obtain ⟨u,s,a,t⟩ := late q calm h
    exact mem.mpr ⟨on,u,s,a,.inl t⟩
  refine ⟨y,mem.mpr ⟨v.live p.plus,r,p.plus,p.parent,.inr ⟨p.tie,p.hit⟩⟩,?_⟩
  intro h
  obtain ⟨u,_,e,t⟩ := late q calm (mem.mp h).2
  change a.s.prev (a.s.g.block y)=some u at e
  have eq := Option.some.inj (p.parent.symm.trans e)
  subst u
  change 0<a.s.g.h r+a.s.g.h y at t
  rw [p.tie] at t
  grind

#print axioms mem
#print axioms riskBound
#print axioms distinct
#print axioms ticking
#print axioms late
#print axioms clearing

end PortChart.Exit.Potential
