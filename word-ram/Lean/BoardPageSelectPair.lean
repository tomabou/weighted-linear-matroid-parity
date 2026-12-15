import BoardPageSelected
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



open Slice.Zone OldCross

include a
theorem insidePicked (m : l∈h.ledger.cs) (sel : x∈h.sites) (on : h.ledger.sets l x=true) :
    l∈h.board.new := by
  have paid := a.paid l m
  exact (h.ledger.replaceAt h.walk).mpr ⟨m,
    (a.visited l m).2 _ (a.exact.2.2.1.mem_iff.mpr sel) on,
    fun eq=>paid.2 (by rw [eq];exact Std.le_refl _)⟩

theorem atDisk (m : l∈h.ledger.cs) (lab : Slice.Mark h.ledger l x) :
    x∈h.sites ↔ l∈h.board.new := by
  have pair := (a.visited l m).1
  have paid := a.paid l m
  have site : x∈h.walk ↔ (h.ledger.link l).1∈h.walk := by
    rcases lab with rfl|rfl
    · exact Iff.rfl
    exact pair.symm
  rw [←a.exact.2.2.1.mem_iff,site]
  exact ⟨fun hit=>(h.ledger.replaceAt h.walk).mpr ⟨m,hit,
    fun eq=>paid.2 (by rw [eq];exact Std.le_refl _)⟩,
    fun n=>((h.ledger.replaceAt h.walk).mp n).2.1⟩

theorem newTip (n : l∈h.board.new) : tip h.ledger l∈h.sites :=
  (a.atDisk (a.visitedFee n).1 Slice.innerTip).mpr n

theorem newBud (n : l∈h.board.new) : h.ledger.stalk l∈h.sites :=
  (a.atDisk (a.visitedFee n).1 Slice.outer).mpr n

include mk
theorem counterPair (cx : h.crossSite k x) (paid : Compensates h k) :
    (∃ l∈h.board.new,Child h.ledger l k ∧ x=h.ledger.stalk l) ∨
    (∃ l∈h.board.new,∃m∈h.board.new, Child h.ledger l k ∧ Child h.ledger m k ∧ l≠m ∧
        h.board.matching (h.ledger.stalk l)=h.ledger.stalk m) := by
  obtain ⟨i,mi,⟨l,d,rfl⟩,pair⟩ := paid
  have nl := (a.atDisk d.key Slice.outer).mp mi
  rcases pair with ⟨m,e,act⟩|off
  · have live := a.oldMatch.maps _ mi
    change h.board.matching _∈h.sites at live
    rw [act] at live
    have nm := (a.atDisk e.key Slice.outer).mp live
    refine .inr ⟨l,nl,m,nm,d,e,?_,act⟩
    rintro rfl
    exact a.oldMatch.non _ mi act.symm
  have on := (Slice.shell a.phase.base ⟨a.cards.shape,a.cards.secure⟩).inside d.key
    (a.visitedFee mk).1 d.ne d.below (cabin_iff.mpr (.inr rfl))
  obtain ⟨_,_,sole⟩ := a.crossing mk
  exact .inl ⟨l,nl,d,(sole _ cx).trans (sole _ ⟨mi,on,off⟩).symm⟩
end Harvest.Contact

#print axioms Harvest.Contact.counterPair
end PortChart.Exit
