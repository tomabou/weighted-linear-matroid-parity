import PortLibraryRead
import PortChartGaugeJoining
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A nested volume uses its *own* stalk. A later parent may hide this
entire collar, but can never split the collar. Thus neither its matching
nor its real witnesses need recomputation; the ancestor's occupancy
condition is relative to the old stalk, not to the active outer stalk. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
open Sweeper (Weather Witness Clear Pass Repair)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {F P : Type} {u : Input F P} {a : Desk F P} {s z : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat} {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}
open ParityBR ParityBRUnique ParitySenderCuts
open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  [LT P] [Std.LawfulOrderLT P] {δ : Lex P}

variable {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}
set_option linter.unusedSectionVars false


open ForestLine.Executable (Shelf)

theorem Books.pushOld (w : Books P) (st : a.s.before c=some r) (t b : Nat)
    (m : k∈w.cs) : (w.folder a c t b).link k=w.link k ∧
    (w.folder a c t b).sets k=w.sets k ∧ (w.folder a c t b).stalk k=w.stalk k := by
  unfold Books.folder
  dsimp only
  rw [st]
  have free : Desk.spare w.cs∉w.cs := fun n=>Nat.lt_irrefl _ (Desk.spareGt n)
  let z := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) (posted w a c t b)
  have h : z.link k=w.link k ∧ z.sets k=w.sets k ∧ z.q k=w.q k := Books.atOld free m
  refine ⟨h.1,h.2.1,?_⟩
  change z.stalk k=w.stalk k
  rw [Books.stalk,Books.stalk,h.1,h.2.1]

theorem Books.pushNew (w : Books P) (st : a.s.before c=some r)
    (fr : a.shelf.Fresh (a.tag c t b)) :
    (w.folder a c t b).cs=Desk.spare w.cs::w.cs ∧
    (w.folder a c t b).sets (Desk.spare w.cs)=area a c t ∧
    (w.folder a c t b).link (Desk.spare w.cs)=joint a t b r ∧
    (w.folder a c t b).stalk (Desk.spare w.cs)=b := by
  unfold Books.folder
  dsimp only
  rw [st]
  let z := w.attach (Desk.spare w.cs) (area a c t) (joint a t b r) (posted w a c t b)
  have e : z.link (Desk.spare w.cs)=joint a t b r := if_pos rfl
  have f : z.sets (Desk.spare w.cs)=area a c t := if_pos rfl
  refine ⟨rfl,f,e,?_⟩
  change z.stalk (Desk.spare w.cs)=b
  rw [Books.stalk,e,f,joint]
  split
  · simp only [atTip,↓reduceIte]
  simp only [atBud fr,Bool.false_eq_true,↓reduceIte]

namespace Volume

variable (q : Volume u a w i (w.stalk k) L) (net : Network u a mark w)
    (m : k∈w.cs) (sub : ∀j∈L,w.sets k j=true) (fr : a.shelf.Fresh (a.tag c t b))
include q net m sub fr

theorem collar : ∀j∈w.stalk k::L,
    j∈a.shelf.axes ∧ area a c t j=area a c t (w.stalk k) := by
  obtain ⟨ax,eq,_⟩ := net.stalk m
  intro j mj
  rcases List.mem_cons.mp mj with rfl|jL
  · exact ⟨ax,rfl⟩
  exact ⟨q.axis jL,areaOld fr (q.axis jL) ax ((net.atKey m (sub _ jL)).symm.trans eq.symm)⟩

theorem hidden (st : a.s.before c=some r) :
    Volume u (a.clip c t b) (w.folder a c t b) i (w.stalk k) L := by
  have inside := q.collar net m sub fr
  refine ⟨q.here,q.nd,fun _ mj=>Shelf.axisRead.mpr (.inl (q.axis mj)),
    fun j mj=>sameBlock fr (q.axis mj) (q.axis q.here) (q.group _ mj),
    q.real,?_,?_⟩
  · intro n mn
    obtain ⟨keys,mask,key,_⟩ := w.pushNew st fr
    rw [keys] at mn
    rcases List.mem_cons.mp mn with rfl|old
    · rw [key,mask]
      have ti : t∉w.stalk k::L := fun mt=>fr.1 (inside _ mt).1
      have bu : b∉w.stalk k::L := fun mb=>fr.2.1 (inside _ mb).1
      refine ⟨by unfold joint;split<;>simp [ti,bu],?_⟩
      intro j mj off on
      exact False.elim (Bool.false_ne_true (off.symm.trans ((inside _ mj).2.symm.trans on)))
    obtain ⟨link,sets,_⟩ := w.pushOld st t b old
    rw [link,sets]
    exact q.saved _ old
  have old := w.foldPos a c t b
  apply Transfer.fixed _ _ _ q.only
  · intro j mj l ml _
    apply w.sameWire fr (q.axis mj.1) (q.axis ml.1)
    apply Bool.eq_iff_iff.mpr
    refine (Shelf.inside fr (q.axis mj.1)).trans (Iff.trans ?_ (Shelf.inside fr (q.axis ml.1)).symm)
    rw [q.group j mj.1,q.group l ml.1]
  · exact fun C h=>.inr ⟨C,(old C).mp h,fun _ _=>Iff.rfl⟩
  exact fun C h=>.inr ⟨C,(old C).mpr h,fun _ _=>Iff.rfl⟩

theorem lifted (st : a.s.before c=some r) (full : Occupies u w (w.stalk k::L)) :
    Occupies u (w.folder a c t b) (w.stalk k::L) := by
  have inside := q.collar net m sub fr
  apply full.lift st (fun _ h=>h) (fun j mj=>⟨j,mj,fun _ _ h=>h⟩)
  intro j mj l ml on
  exact (inside _ ml).2.trans ((inside _ mj).2.symm.trans on)

end Volume
#print axioms Books.pushOld
#print axioms Books.pushNew
#print axioms Volume.collar
#print axioms Volume.hidden
#print axioms Volume.lifted
end PortChart.Exit
