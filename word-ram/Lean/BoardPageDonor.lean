import BoardPageNoBridge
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

open PortPivot ParityLayout ParityBridge
namespace Harvest.Contact
local notation "B" => (reserve h.board)
local notation "A" => (h.restarted u routes)
variable (a : h.Contact sc u) (busy : h.Busy u)
  (p : Folios sc u h.front h.ledger routes) (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (mk : k∈h.board.new)
  (c : Child (reserve h.board) j k)
  (no : ¬ Slice.Lead (h.restarted u routes) (reserve h.board) k j)
  {disc : Disc} {m : Nat}




include a busy mk
theorem donor (routes : Nat→List Nat) :
    ∃r,Pivot (h.restarted u routes).desk.shelf (B) k r ∧ r∉nextRoutes h routes k := by
  let R (g : Tray F) (l : Nat) := l∈h.board.new → ∃r,Pivot g (B) l r ∧ r∉nextRoutes h routes l
  have stable : Stable (B) R := by
    intro g s l kept yes new
    obtain ⟨r,pvt,off⟩ := yes new
    have tipOn := ((Docket.vault a.vault).both pvt.key).1
    refine ⟨r,⟨pvt.key,pvt.inside,?_,pvt.tight⟩,off⟩
    rw [Touch,kept.inside _ _ tipOn pvt.inside,kept.inside _ _ pvt.inside tipOn]
    exact pvt.hit
  have sweepRule : Rule sc u (B) (selector h) (rack h.board) R := by
    intro g l ls reach v key _ new
    obtain ⟨r,choose,pvt,step⟩ := touchesContact a busy new reach
    refine ⟨r,?_,?_⟩
    · rw [step]
      exact pvt.persists (Reopen.Gauge.done v pvt).2.1.toRestricts (exclusive v pvt.key).2
    intro yes
    exact ((generatedContact a routes reach choose _).mp yes).2.2.2.1 rfl
  change ∃r,Pivot (post h routes) (B) k r ∧ _
  rw [postEq]
  exact certify a.vault stable sweepRule _ (List.mem_reverse.mpr (List.mem_append_right _ mk)) mk

include p both prior c no
theorem donorSibling (adm : (B).stalk j∈nextRoutes h routes k) :
    ∃l,Child (B) l k ∧ l≠j ∧ Pivot (A).desk.shelf (B) k ((B).stalk l) ∧
      (B).stalk l∉nextRoutes h routes k := by
  obtain ⟨r,pvt,away⟩ := a.donor busy mk routes
  have start := a.restart busy p
  have v := start.tour.vault
  have raw := Reopen.Gauge.removed v pvt
    (fun l d=>start.folios.stored l d.key)
  have edge : ((B).wires (A).desk).edge r (tip (B) k) :=
    Slice.reverseEdge ⟨pvt.hit,pvt.tight⟩
  have empty (l : Nat) (d : Child (B) l k) (on : (B).sets l r=true) :=
    a.noTip busy p both prior mk c no d on edge
  obtain ⟨l,b,face⟩ := rawFace v pvt.key raw
  rcases face with ⟨d,child,_,side⟩|⟨real,_⟩
  · rcases side with ⟨_,yes⟩|⟨_,eq⟩
    · exact False.elim (empty _ child yes)
    subst r
    refine ⟨d,child,?_,pvt,away⟩
    intro same
    subst d
    exact away adm
  obtain ⟨d,key,on⟩ := a.noBare busy p both prior mk c no real pvt.inside
  exact False.elim (empty d key on)

end Harvest.Contact

#print axioms Harvest.Contact.donorSibling
end PortChart.Exit
