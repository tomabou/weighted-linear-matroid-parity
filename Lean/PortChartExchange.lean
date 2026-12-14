import PortChartRewire

/-!
# Normalized Desk → exact Proposal and represented basis update

The old graph is never re-searched. The records below are per-state,
per-unit facts, not a proposed matching, successful path, or Plan.
No old ParityPad ground matrix occurs in the resulting exchange.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityBare ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}

open ParitySenderCuts ParityDefect
variable [Field F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]
  {sc : Scalars P}

def Books.validPath (w : Books P) (L : List Nat) :=
  ∀ k ∈ w.cs, 0 < w.q k → Odd (w.sets k) L

namespace Escrow
variable (e : Escrow sc u a mark w)

variable [Std.IsLinearOrder P]

theorem layoutBoard (sp : a.shelf.Sparse) (protect : ProtectedLinks a w)
    (top : Topology w) (path : a.shelf.Cut L) (sites : L ⊆ a.shelf.axes)
    (visit : w.Visits L) (tested : w.validPath L) :
    let b := w.patch a L
    ParityConnect.Board (e.nextDual sp L) b.B' b.N' b.H b.R b.Z b.gate b.old b.new := by
  obtain ⟨rs,cs⟩ := e.priorLabels visit
  have counts (k : Nat) :
      pop (w.zones a.vacant k) (a.shelf.chosenRows L ++ a.shelf.chosenCols L) =
      pop (w.sets k) L := (pop_perm _ path.listed).symm.trans (w.zonesPop (a:=a) sites k)
  refine ⟨e.labels sp.1 visit,rs,cs,
    ⟨cloneLam w _ top,?_,(e.cloneOrder top).filter _,(e.cloneOrder top).filter _,?_,?_,?_⟩,
    fun _ m => e.priorSecure sp protect m,fun _ m => e.billed m⟩
  · intro k mk
    apply e.ownerAt L
    rcases List.mem_append.mp mk with old|new
    · exact ((w.retainedAt L).mp old).1
    exact ((w.replaceAt L).mp new).1
  · intro k mk
    have yes := (w.retainedAt L).mp mk
    exact (counts k).trans (Classical.byContradiction
      (fun nz => yes.2 ((visit.crosses e.toNetwork yes.1).mp nz)))
  · intro k
    change k ∈ w.replacements L ↔ k ∈ w.cs ∧
      0 < w.q k ∧ pop (w.zones a.vacant k) (a.shelf.chosenRows L ++ a.shelf.chosenCols L) ≠ 0
    rw [counts,w.replaceAt]
    constructor
    · rintro ⟨m,use,nonzero⟩
      have nonneg := e.ledger.nonneg _ m
      exact ⟨m,by grind,(visit.crosses e.toNetwork m).mpr use⟩
    rintro ⟨m,pos,seen⟩
    exact ⟨m,(visit.crosses e.toNetwork m).mp seen,fun h => pos.2 (by rw [h]; exact Std.le_refl _)⟩
  intro k m pos
  change Odd (w.zones a.vacant k) (a.shelf.chosenRows L ++ a.shelf.chosenCols L)
  unfold Odd
  rw [counts]
  exact tested k m pos

#print axioms layoutBoard
end Escrow

variable [DecidableEq F]

/-- Static facts for every reached block, not for a particular route. -/
structure Cards (u : Input F P) (s : Frontline F P) (w : Books P) (d : Diary) : Prop where
  openEdges : OpenEdges s.desk
  shape : Topology w
  secure : ProtectedLinks s.desk w
  ports : d.Ports s.desk (w.wires s.desk)
  traces : d.Traces s.desk (w.wires s.desk) (graph u)
  saved : SavedWires s.desk w d

/-- Only the raw diary, shelf, cut book, and two addresses are read. -/
def Books.propose (w : Books P) (s : Frontline F P) (d : Diary) (x y : Nat) :=
  w.patch s.desk (d.walk s.desk x y)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
namespace Cards
variable (cards : Cards u s w d) (e : Escrow sc u s.desk s.mark w)
  (ready : s.Ready sc (normalized u) u.rows (ends (graph u)))
  (contact : s.desk.meet = some (x,y)) (apart : s.desk.ancestorAt x ≠ s.desk.ancestorAt y)
include cards e ready contact apart

theorem oddPath : w.validPath (d.walk s.desk x y) := by
  have h := e.labelled ready.table ready.live cards.openEdges cards.ports cards.traces contact apart
  have eq := ready.live.pathWalk (e.window ready.live cards.openEdges) cards.ports h.left h.right
  intro k m pos
  rw [←eq]
  exact ParitySenderCuts.oddPath h.left h.right h.diff h.saved h.marks ⟨k,m,pos,rfl⟩

theorem justOne :
    let b := w.propose s d x y
    ParityBR.Unique (w.reservedGraph s.desk) (fun i => i ∈ b.X ++ b.Y) := by
  have loc := e.window ready.live cards.openEdges
  have sub := ready.live.onShelf loc cards.ports contact apart
  have split := ready.live.partsAt loc cards.ports contact apart
  exact ParityBRUnique.retype (fun _ => split.mem_iff)
    (w.sameUnique (a:=s.desk) sub (ready.live.pathUnique loc cards.ports contact apart).2)

theorem plan :
    let b := w.propose s d x y
    ParityAugPrice.Plan (e.nextDual ready.live.sparse (d.walk s.desk x y))
      b.M b.B b.N b.B' b.N' b.H b.D b.E b.U b.W b.R b.Z b.oldGates b.newGates := by
  have loc := e.window ready.live cards.openEdges
  have sub := ready.live.onShelf loc cards.ports contact apart
  have cut := e.transaction ready.live cards.openEdges cards.ports contact apart
  exact ParityConnect.sizePlan
    (e.layoutBoard ready.live.sparse cards.secure cards.shape cut sub
      (cards.saved.walkWord ready.live contact) (cards.oddPath e ready contact apart)) cut.exact.1

theorem after :
    let b := w.propose s d x y
    ParityRound.Output (e.nextDual ready.live.sparse (d.walk s.desk x y))
      (normalized u) u.rows b.M b.B b.N b.B' b.N' b.D b.E b.U b.W b.R b.Z b.oldGates b.newGates :=
  ParityRound.augment _ (cards.plan e ready contact apart)
    ready.table.real (Escrow.relabel w ready.table _) (cards.justOne e ready contact apart)

theorem twoLess :
    let b := w.propose s d x y
    AP1 b.B (b.R ++ b.Z) (graph u) ∧
    defect b.B (graph u) = defect b.B' (graph u) + 2 := by
  have h := e.labelled ready.table ready.live cards.openEdges cards.ports cards.traces contact apart
  have before := ParitySenderReal.ap1 h.left h.right h.diff h.data
  have z := cards.plan e ready contact apart
  let b := w.propose s d x y
  have one : AP1 b.B (b.R ++ b.Z) (graph u) := by
    apply ParitySenderReal.project before
    intro i hi
    have real := ready.table.part.subset hi
    change i ∈ b.B ++ b.N at real
    have off : i ∉ b.U++b.W := by
      intro m
      have old : i ∈ s.desk.shelf.B ++ s.desk.shelf.N := real
      have dum : i ∈ s.desk.shelf.D ++ s.desk.shelf.E := by
        rcases List.mem_append.mp m with m|m
        · exact List.mem_append_left _ (List.mem_filter.mp m).1
        exact List.mem_append_right _ (List.mem_filter.mp m).1
      have n := (grouping _ _ _ _).nodup_iff.mp ready.live.sparse.1
      exact (List.nodup_append.mp n).2.2 _ old _ dum rfl
    rw [h.listed.mem_iff]
    change i ∈ (b.R++b.U)++(b.Z++b.W) ↔ _
    simp only [List.mem_append] at off ⊢
    grind
  exact ⟨one,ParityDefect.decrease z.labels one⟩

theorem verified :
    let L := d.walk s.desk x y
    let b := w.propose s d x y
    Basis (normalized u) u.rows b.B' ∧ defect b.B (graph u) = defect b.B' (graph u) + 2 ∧
      L.Perm (b.X++b.Y) ∧ (b.X++b.Y).Nodup ∧ b.X ≠ [] ∧
      ParityNonzero.Only b.M b.X b.Y b.matching := by
  have cut := e.transaction ready.live cards.openEdges cards.ports contact apart
  exact ⟨(cards.after e ready contact apart).1,(cards.twoLess e ready contact apart).2,
    cut.listed,cut.unique,cut.live,cut.recovered⟩

#print axioms oddPath
#print axioms justOne
#print axioms plan
#print axioms after
#print axioms twoLess
#print axioms verified
end Cards
end PortChart.Exit
