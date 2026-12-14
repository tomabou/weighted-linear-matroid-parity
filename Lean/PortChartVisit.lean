import PortChartWalkCut

/-! # Deriving gate visits from local unit words

The two local checks below do not mention either winning endpoint,
the assembled path, or the number of cuts. They are imposed on the
whole word of one reached block, never on a half-visited dummy pair.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

def Books.Visits (w : Books P) (L : List Nat) : Prop :=
  ∀ k ∈ w.cs, ((w.link k).1 ∈ L ↔ (w.link k).2 ∈ L) ∧
    ∀ i ∈ L, w.sets k i = true → (w.link k).1 ∈ L

structure SavedWires (a : Desk F P) (w : Books P) (d : Diary) : Prop where
  first : ∀ v, a.s.g.role v = .plus → a.s.prev (a.s.g.block v) = none → w.Visits (d.J v)
  fork : ∀ v r, a.s.g.role v = .plus → a.s.prev (a.s.g.block v) = some r →
    w.Visits (d.I v ++ d.J v)

namespace Books.Visits

theorem empty (w : Books P) : w.Visits [] := by simp [Visits]

theorem append (l : w.Visits L) (r : w.Visits H) : w.Visits (L ++ H) := by
  intro k m
  obtain ⟨a,h⟩ := l k m
  obtain ⟨b,g⟩ := r k m
  simp only [List.mem_append]
  exact ⟨or_congr a b,fun i p mk => p.imp (fun z => h _ z mk) (fun z => g _ z mk)⟩

theorem perm (l : w.Visits L) (e : L.Perm H) : w.Visits H := by
  intro k m
  simp only [←e.mem_iff]
  exact l k m

theorem crosses (l : w.Visits L) (h : Network u a mark w) (m : k ∈ w.cs) :
    pop (w.sets k) L ≠ 0 ↔ (w.link k).1 ∈ L := by
  obtain ⟨paired,touch⟩ := l k m
  constructor
  · intro nz
    exact Classical.byContradiction (fun miss =>
      nz ((ParityTight.zero _).mpr (fun i mi ok => miss (touch i mi ok))))
  intro r zero
  have falseAt := (ParityTight.zero _).mp zero
  exact (h.own k m k m).mpr rfl
    ((Bool.eq_false_iff.mpr (falseAt _ r)).trans
      (Bool.eq_false_iff.mpr (falseAt _ (paired.mp r))).symm)

theorem subLists (l : w.Visits L) (h : Network u a mark w) :
    take a.shelf.D L = (w.cs.filter (fun k => decide ((w.link k).1 ∈ L))).map
      (fun k => (w.link k).1) ∧
    take a.shelf.E L = (w.cs.filter (fun k => decide ((w.link k).1 ∈ L))).map
      (fun k => (w.link k).2) ∧
    stay a.shelf.D L = (w.cs.filter (fun k => decide ((w.link k).1 ∉ L))).map
      (fun k => (w.link k).1) ∧
    stay a.shelf.E L = (w.cs.filter (fun k => decide ((w.link k).1 ∉ L))).map
      (fun k => (w.link k).2) := by
  have e : w.cs.filter (fun k => decide ((w.link k).2 ∈ L)) =
      w.cs.filter (fun k => decide ((w.link k).1 ∈ L)) :=
    List.filter_congr (fun k m => by simp only [(l k m).1])
  have f : w.cs.filter (fun k => decide ((w.link k).2 ∉ L)) =
      w.cs.filter (fun k => decide ((w.link k).1 ∉ L)) :=
    List.filter_congr (fun k m => by simp only [(l k m).1])
  rw [h.layout.1,h.layout.2]
  simp only [take,stay,dr,dc,Books.ds,List.map_map,Function.comp_def,List.filter_map,e,f]
  exact ⟨True.intro,True.intro,True.intro,True.intro⟩

theorem equal (l : w.Visits L) (h : Network u a mark w) :
    (take a.shelf.D L).length = (take a.shelf.E L).length := by
  obtain ⟨r,z,_⟩ := l.subLists h
  rw [r,z,List.length_map,List.length_map]

#print axioms empty
#print axioms append
#print axioms perm
#print axioms crosses
#print axioms subLists
#print axioms equal
end Books.Visits

namespace SavedWires
variable (t : SavedWires a w d)
include t

theorem tailWord {unit : ParityUnits.Units a.s.g Nat} {xs : List Nat}
    (prev : unit.prev = a.s.prev) (r : Way unit i xs j) :
    w.Visits (xs.flatMap (fun y => d.I y ++ d.J y)) := by
  induction r with
  | last => exact Books.Visits.empty _
  | next m e _ ih =>
    rw [prev] at e
    exact (t.fork _ _ m e).append ih

variable [Field F] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

theorem armWord (v : a.LiveState sc) (m : a.s.g.role i = .plus) :
    w.Visits (d.armAt a i) := by
  obtain ⟨root,way⟩ := generated v.family m
  rw [Diary.armAt,v.trackRead m]
  exact (t.first _ (ParitySenderTrack.start way) root).append (t.tailWord rfl way)

theorem walkWord [DecidableEq F] [DecidableEq P] (v : a.LiveState sc)
    (h : a.meet = some (x,y)) : w.Visits (d.walk a x y) := by
  obtain ⟨⟨_,mx,my⟩,_⟩ := v.found h
  exact (t.armWord v mx).append (t.armWord v my)

#print axioms tailWord
#print axioms armWord
#print axioms walkWord
end SavedWires
end PortChart.Exit
