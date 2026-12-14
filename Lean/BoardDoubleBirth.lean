import BoardDoubleDirect
import PortChartBorderWord
/-! Both orientations of a fresh gate and all older nested gates retain
the complementary incidence restriction. The new bud is the external,
not the interior, masked copy. -/
namespace PortChart.Exit.Double
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable ParityProjection BoardCalendar
open ForestLine (Touch)
open ForestLine.Executable.Desk (Response)
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j k d x y r t b : Nat} {c : Cutout}
  {sc : Scalars P}

open ParityInsert
omit [IntModule P] [LE P] in
theorem noInside {S : ForestLine.Executable.Shelf F} {C : Clip}
    (v : S.Sparse) (fr : S.Fresh C) (st : C.stem=some r)
    (mi : i∈S.axes) (ii : C.inside i=true) :
    ¬Touch (S.applyClip C).M C.bud i := by
  intro hit
  obtain ⟨it,_⟩ := Shelf.freed fr mi
  rw [Shelf.applyClip,st] at hit
  dsimp only at hit
  split at hit
  · have sp := Shelf.prepared v fr.1 fr.2.1 fr.2.2 C r false
    have n : C.bud∈(S.prepare C r false C.tip C.bud).cols :=
      List.mem_append_right _ List.mem_cons_self
    have bad := hit.resolve_left (fun z=>Shelf.noCross sp (sp.2 _ _ z).1 n)
    simp only [Shelf.prepare,ParityInsert.create,Bool.false_eq_true,↓reduceIte,border,
      ite_eq_right it,external,ii,ne_eq,not_true_eq_false] at bad
  have sp := Shelf.prepared v fr.2.1 fr.1 fr.2.2.symm C r true
  have n : C.bud∈(S.prepare C r true C.bud C.tip).rows :=
    List.mem_append_right _ List.mem_cons_self
  have bad := hit.resolve_right (fun z=>Shelf.noCross sp n (sp.2 _ _ z).2)
  simp only [Shelf.prepare,ParityInsert.create,↓reduceIte,border,
    ite_eq_right it,external,ii,ne_eq,not_true_eq_false] at bad

variable (fr : a.shelf.Fresh (a.tag c t b)) (sp : a.shelf.Sparse)
  (n : Network u a mark w) (old : Double a.shelf w)

include fr sp in
theorem born (st : a.s.before c=some r)
    (inside : area a c t i=true)
    (hit : Touch (a.clip c t b).shelf.M b i) : i=t := by
  rcases _root_.of_decide_eq_true inside with eq|⟨mi,act⟩
  · exact eq
  exact False.elim (noInside sp fr (r:=r) st mi ((Shelf.inside fr mi).mpr act) hit)

include fr n old in
theorem same (mk : k∈w.cs) (inside : w.sets k i=true)
    (hit : Touch (a.clip c t b).shelf.M (w.stalk k) i) : i=w.tip k := by
  have mi := n.loc.scope k mk i inside
  have md := (n.stalk mk).1
  have eq := (n.stalk mk).2.1.trans (n.atKey mk inside)
  have side : (a.tag c t b).inside (w.stalk k)=(a.tag c t b).inside i := by
    apply Bool.eq_iff_iff.mpr
    exact (Shelf.inside fr md).trans (by rw [eq];exact (Shelf.inside fr mi).symm)
  exact old _ mk i inside ((sameBank fr md mi side).mpr hit)

include fr sp n old in
theorem folded (st : a.s.before c=some r) :
    Double (a.clip c t b).shelf (w.folder a c t b) := by
  unfold Books.folder
  rw [st]
  generalize install w.p a.s.g.h (a.tag c t b) = p
  let z := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) p
  change Double _ z
  intro k m i inner hit
  rcases List.mem_cons.mp m with eq|mk
  · subst k
    have link : z.link (Desk.spare w.cs)=joint a t b r := ite_eq_left rfl
    have sets : z.sets (Desk.spare w.cs)=area a c t := ite_eq_left rfl
    rw [sets] at inner
    have slots : z.stalk (Desk.spare w.cs)=b ∧ z.tip (Desk.spare w.cs)=t := by
      simp only [Books.stalk,Books.tip,sets,link,joint]
      split <;> simp only [atTip,atBud fr,Bool.false_eq_true,↓reduceIte,and_self]
    rw [slots.1] at hit
    rw [slots.2]
    exact born fr sp st inner hit
  have free : Desk.spare w.cs ∉ w.cs := fun e => Nat.lt_irrefl _ (Desk.spareGt e)
  have link : z.link k=w.link k := (Books.atOld free mk).1
  have sets : z.sets k=w.sets k := (Books.atOld free mk).2.1
  rw [sets] at inner
  rw [Books.stalk,sets,link] at hit
  rw [Books.tip,sets,link]
  exact same fr n old mk inner hit

#print axioms born
#print axioms same
#print axioms folded
end PortChart.Exit.Double
