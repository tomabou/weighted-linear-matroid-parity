import BoardVolumePage
import PortChartContactLibrary
/-! Current exact reduction of the post-exchange library obligation.
Only the touched keys receive new pages. Even at a nested touched key,
the computational definition uses no witnesses or matching oracle. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}


theorem stagedMember {g : ForestLine.Executable.Shelf F} (v : Vault sc u g w)
    (even : u.m%2=0) (origin : Lex P)
    (ci : InPlay (desk u g w origin routes) i)
    (mb : Reopen.marker u w (Reopen.block u w i)=some (w.stalk k))
    (ne : i≠w.stalk k) (mk : k∈w.cs) : i∈routes k := by
  obtain ⟨j,t,e,b⟩ := markerAt v mb
  have same : k=j := budUnique v mk t.1 b
  subst j
  rcases ci with active|⟨live,idle⟩
  · have plusI : role u g w routes i=.plus := of_decide_eq_true active
    have hi := (Reopen.plus.mp plusI).1
    have lane := (Reopen.plus.mp plusI).2.1
    rw [Reopen.block,hi] at e
    change i/2=PortController.grand u+k at e
    omega
  have key := (blockAt v even live).mp e
  exact (normalIdle key).mp idle |>.resolve_left ne

namespace Harvest
/-- A real support and an admissible internal matching with no competitor
on the same support. The decoding algorithm uses neither of them. -/
def PageTargets (h : Harvest F P) (u : Input F P) (routes : Nat→List Nat) : Prop :=
  ∀ k∈h.board.new, ∀ i∈nextRoutes h routes k,
    Slice.HasPage u (h.restarted u routes) (reserve h.board) k i

def reload (h : Harvest F P) (sc : Scalars P) (u : Input F P)
    (storage : Nat→Nat→List Nat) (k : Nat) :=
  if k∈h.board.old then storage k else Slice.readWord sc u (reserve h.board) k

theorem necessary (lib : Library u (h.restarted u routes) (reserve h.board)
    (nextRoutes h routes) storage) : h.PageTargets u routes := by
  intro k mk i mi
  have a : k∈(reserve h.board).cs := List.mem_reverse.mpr (List.mem_append_right _ mk)
  exact Slice.tracked (lib.stored k a i mi)

/-- Under the actual signed contact hypotheses (including all dormant
volumes before the exchange), the remaining pointwise claim is both
necessary and sufficient. -/
theorem Contact.reloaded (a : h.Contact sc u) (busy : h.Busy u)
    (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
    (lib : Library u h.front h.ledger routes storage) :
    Library u (h.restarted u routes) (reserve h.board) (nextRoutes h routes)
      (h.reload sc u storage) ↔ h.PageTargets u routes := by
  refine ⟨necessary,?_⟩
  intro pages
  have restart := a.restart busy p
  have v := restart.tour.vault
  constructor
  · intro k mk i mi
    rw [reload]
    split
    · rename_i old
      exact a.stored busy p both lib old mi
    rename_i fresh
    have new := (List.mem_append.mp (List.mem_reverse.mp mk)).resolve_left fresh
    exact Slice.extracted restart.present.base mk (Docket.vault v)
      restart.present.even restart.present.free (pages k new i mi)
  intro i b ci mb ne k mk eq
  subst b
  exact stagedMember v restart.present.even h.front.desk.s.origin ci mb ne mk

#print axioms Contact.reloaded
end Harvest
end PortChart.Exit
