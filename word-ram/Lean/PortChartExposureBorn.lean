import PortChartExposureFold

/-! The new tip is sealed. The receiving mouth of the new cut also
has no exterior incidence. Every exposed point of the new cut was
therefore in the old bend's actual keep list. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ParityProjection
open ForestLine.Executable
open ForestLine (Touch)
open ParityInsert (create border external alpha)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600

variable {F : Type} [Field F] {M : Nat→Nat→F} {U : Nat→Bool}
  {r g t b i j : Nat}

theorem columnMouth (hp : M r g≠0) (inside : U g=true) (outside : U j=false)
    (gt : g≠t) (gb : g≠b) (jt : j≠t) (jb : j≠b) (gz : M g j=0) :
    ¬Touch (create false U U M r g t b) g j := by
  have rr := (ParityInsert.clears_entry (t:=t) (d:=b) hp inside outside jt gb).1
  have ll : create false U U M r g t b g j=0 := by
    simp only [create,Bool.false_eq_true,ite_false,border,ite_eq_right gt,ite_eq_right jb,
      external,inside,ite_true,gz]
    grind
  exact fun h=>h.elim (fun n=>n ll) (fun n=>n rr)

variable {P : Type} [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {a : Desk F P} {c : Cutout} {x y : Nat}

theorem clipMouth (sp : a.shelf.Sparse) (fresh : a.shelf.Fresh (a.tag c t b))
    (stem : a.s.before c=some r) (pivot : Touch a.shelf.M r (a.s.mouth c))
    (jm : j∈a.shelf.axes) (inside : (a.tag c t b).inside (a.s.mouth c)=true)
    (outside : (a.tag c t b).inside j=false) :
    ¬Touch (a.clip c t b).shelf.M (a.s.mouth c) j := by
  let d := a.tag c t b
  let g := a.s.mouth c
  have pm := (Shelf.places sp pivot).2
  obtain ⟨gt,gb⟩ := Shelf.freed fresh pm
  obtain ⟨jt,jb⟩ := Shelf.freed fresh jm
  have ds : d.stem=some r := stem
  change ¬Touch (a.shelf.applyClip d).M g j
  rw [Shelf.applyClip,ds]
  dsimp only
  by_cases hr : r∈a.shelf.rows
  · have nz : a.shelf.M r g≠0 := pivot.resolve_right (fun h=>Shelf.noCross sp hr (sp.2 _ _ h).2)
    have zero : a.shelf.M g j=0 := Classical.byContradiction (fun h=>Shelf.noCross sp (sp.2 _ _ h).1 (sp.2 _ _ nz).2)
    rw [ite_eq_left hr]
    exact columnMouth nz inside outside gt gb jt jb zero
  have nz : a.shelf.M g r≠0 := pivot.resolve_left (fun h=>hr (sp.2 _ _ h).1)
  have zero : a.shelf.M j g=0 := Classical.byContradiction (fun h=>Shelf.noCross sp (sp.2 _ _ nz).1 (sp.2 _ _ h).2)
  rw [ite_eq_right hr]
  change ¬Touch (create true d.inside d.inside a.shelf.M r g b t) g j
  intro edge
  have swapped : Touch (create false d.inside d.inside (turn a.shelf.M) r g t b) g j := by
    rcases edge with h|h
    · exact .inr (by rwa [←ParityInsert.transpose])
    exact .inl (by rwa [←ParityInsert.transpose])
  exact columnMouth (M:=turn a.shelf.M) nz inside outside gt gb jt jb zero swapped

theorem bornData (fresh : a.shelf.Fresh (a.tag c t b)) (stem : a.s.before c=some r) :
    let k := Desk.spare w.cs
    let v := w.folder a c t b
    v.sets k=area a c t ∧ bud v k=b := by
  have on : (w.folder a c t b).sets (Desk.spare w.cs)=area a c t := by
    simp [Books.folder,stem,Books.attach,widen]
  have lk : (w.folder a c t b).link (Desk.spare w.cs)=joint a t b r := by
    simp [Books.folder,stem,Books.attach]
  refine ⟨on,?_⟩
  unfold bud
  rw [on,lk]
  by_cases hr : r∈a.shelf.rows
  · simp [joint,hr,atTip]
  simp [joint,hr,atBud fresh]

theorem exposedBorn (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fresh : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)
    (inn : (w.folder s.desk c t b).sets (Desk.spare w.cs) i=true)
    (ex : exposed (s.desk.clip c t b).shelf (w.folder s.desk c t b) (Desk.spare w.cs) i) :
    s.desk.s.keep c i := by
  let a := s.desk
  let d := a.tag c t b
  let live := base.base.armed.ready.live
  have ⟨mask,newBud⟩ := bornData (w:=w) fresh stem
  rw [mask] at inn
  obtain ⟨j,jout,touch⟩ := ex
  have jAway : ¬ (area a c t j=true ∨ j=b) := by
    intro h
    apply Bool.false_ne_true (jout.symm.trans (cabin_iff.mpr _))
    rwa [mask,newBud]
  have oj : area a c t j=false := Bool.eq_false_iff.mpr (fun h=>jAway (.inl h))
  have nb : j≠b := fun h=>jAway (.inr h)
  have nt : j≠t := fun h=>jAway (.inl (h.symm ▸ atTip a c t))
  rcases _root_.of_decide_eq_true inn with rfl|⟨im,inside⟩
  · exact False.elim (nb (exposedOutside live.sparse fresh stem oj touch.symm))
  have jm : j∈a.shelf.axes := by
    rcases Shelf.axisRead.mp (Shelf.places (Shelf.sparse live.sparse fresh) touch).2 with h|⟨_,h⟩
    · exact h
    exact (h.elim nt nb).elim
  have jo : a.s.g.block j∉c.keys a.s.g.block := fun h=>jAway (.inl (decide_eq_true (.inr ⟨jm,h⟩)))
  have off : d.inside j=false := Bool.eq_false_iff.mpr (fun h=>jo ((Shelf.inside fresh jm).mp h))
  obtain ⟨ro,gi,_⟩ := Book.opening live.book rfl fork stem
  have pivot := (live.oldStem rfl fork stem).2.2
  have gm := (Shelf.places live.sparse pivot).2
  have gon : d.inside (a.s.mouth c)=true := (Shelf.inside fresh gm).mpr gi
  have ne : i≠a.s.mouth c := fun h=>clipMouth live.sparse fresh stem pivot jm gon off (h ▸ touch)
  obtain ⟨source,same,old⟩ : ∃ z,a.s.g.block z∉c.keys a.s.g.block ∧ Touch a.shelf.M i z := by
    rcases clipSource fresh im stem touch with old|⟨_,old⟩|⟨q,_⟩
    · exact ⟨j,jo,old⟩
    · exact ⟨r,ro,old⟩
    exact False.elim (Bool.false_ne_true (q.symm.trans ((Shelf.inside fresh im).mpr inside)))
  obtain ⟨v,plus,block⟩ := fork.points inside
  have can := (base.base.shield.openEdges i source old (fun eq=>same (eq ▸ inside))).resolve_right
    (fun idle=>live.idle i im idle v plus block)
  exact ⟨can,inside,.inr ne⟩

#print axioms exposedBorn
end PortChart.Exit.Reopen.Gauge
