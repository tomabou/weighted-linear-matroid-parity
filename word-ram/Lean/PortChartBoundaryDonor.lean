import PortChartBoundaryInter
import BoardFluxHush
/-! A silent second witness is forced by the old route, not assumed as
an invariant. The page at an exposed full-price port omits that port;
its tip must be matched to a different, hence externally silent, port. -/
namespace PortChart.Exit.Boundary
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ParityShieldRound ParityShieldCarry ForestLine.Executable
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

open ParityBridge ParityInsertAug ParityNonzero ParityConnectPivot
  PortChart.Boundary ParityBud
open ParityPivotDual (col)
variable {b : Proposal F (Lex P)} {G : ParityBR.Graph Nat}
  {v n : Nat→Lex P} {A M : Nat→Nat→F} {e r t : Nat}

variable {side : Bool} {o d : Option Nat} {z g : Nat}


open ParityShieldPort (depth)
open PortPivot
variable (a : h.Contact sc u) (pkt : Packet h.board M v)
  (zero : Zero h.board v)
local notation "B" => h.board
local notation "W" => h.ledger
local notation "D₀" => bud h.ledger k
local notation "T₀" => tip h.ledger k
local notation "dep" => depth h.board.zones h.board.p h.board.cs

variable {m : Nat→Nat} {N : Nat→Nat→F}
  (busy : h.Busy u) (p : Folios sc u h.front h.ledger routes)
  (both : Double h.front.desk.shelf h.ledger)
  (prior : Archive u h.front h.ledger routes storage)
  (guarded : Guarded h u routes M N v)
  (mk : k∈h.board.new) (c : Child (reserve h.board) j k)
  (one : Only (h.board.installed h.board.matching) (h.board.X++h.board.C)
    (h.board.Y++h.board.T) m)
local notation "R₀" => reserve h.board
local notation "A₀" => h.restarted u routes

open Flow
variable {xs ys : List Nat} {α β γ : Nat→F}


include a
theorem partitionEdge (hit : Touch h.front.desk.shelf.M x y) :
    (x∈(B).beforeRows ∧ y∈(B).beforeCols ∧ (B).M x y≠0) ∨
    (y∈(B).beforeRows ∧ x∈(B).beforeCols ∧ (B).M y x≠0) := by
  have old:=a.phase.base.armed.ready.live.sparse
  rcases hit with t|t
  · obtain ⟨r,c⟩:=old.2 _ _ t
    exact .inl ⟨(decks h).1.subset r,(decks h).2.subset c,t⟩
  obtain ⟨r,c⟩:=old.2 _ _ t
  exact .inr ⟨(decks h).1.subset r,(decks h).2.subset c,t⟩

theorem apartSide (rx : x∈originalList (B) side) (cx : x∈originalList (B) (!side)) :
    False := by
  have q:=(List.nodup_append.mp a.annotation.grid).2.2
  cases side
  · exact q _ (List.mem_append_left _ cx) _ (List.mem_append_left _ rx) rfl
  exact q _ (List.mem_append_left _ rx) _ (List.mem_append_left _ cx) rfl

theorem selfOut (hit : Touch h.front.desk.shelf.M x x) : False := by
  rcases partitionEdge a hit with t|t <;>
    exact apartSide (side:=true) a t.1 t.2.1

theorem directOld (rx : x∈originalList (B) side) (hit : Touch h.front.desk.shelf.M x y) :
    y∈originalList (B) (!side) ∧ panel (B) side x y≠0 := by
  rcases partitionEdge a hit with ⟨r₁,c₁,t⟩|⟨r₁,c₁,t⟩
  · cases side
    · exact (apartSide (side:=false) a rx r₁).elim
    exact ⟨c₁,by change (B).installed (B).matching x y≠0;rw [Boundary.inside a.annotation r₁ c₁];exact t⟩
  cases side
  · exact ⟨r₁,by change (B).installed (B).matching y x≠0;rw [Boundary.inside a.annotation r₁ c₁];exact t⟩
  exact (apartSide (side:=true) a rx c₁).elim

include pkt
theorem wireCost (xy : ((W).wires h.front.desk).edge x y) :
    (B).amount x y=v x+v y := by
  rcases partitionEdge a xy.1 with ⟨r₁,c₁,_⟩|⟨r₁,c₁,_⟩
  · exact oldCost a pkt r₁ c₁ xy
  rw [reflectSep,AddCommMonoid.add_comm]
  exact oldCost a pkt r₁ c₁ (Slice.reverseEdge xy)

include both in
theorem silentPass (mx : x∈originalList (B) side)
    (donor : Pivot h.front.desk.shelf (W) k x)
    (shy : ¬exposed h.front.desk.shelf (W) k x) : Silent (B) v side k x := by
  intro i mi out fee
  apply Classical.byContradiction
  intro hit
  have r₀ : Origin (B) side x x none := .first mx
  obtain ⟨z,d,s₀⟩:=originAt mi
  have on:=(oldMask a r₀ k).trans donor.inside
  have wire:=baseWire a pkt donor.key r₀ s₀ on out hit fee
  have off:=(oldMask a s₀ k).symm.trans (distance a.annotation donor.key r₀ s₀ on out hit).2.1
  have nt : z≠bud (W) k := by
    intro e
    subst z
    have eq : x=tip (W) k:=both _ donor.key x donor.inside wire.1.symm
    have t:=donor.hit
    rw [eq] at t
    exact selfOut a t
  exact shy ⟨z,by simp [cabin,off,nt],wire.1⟩

omit pkt in
include prior p in
theorem secondDonor (old : Pivot h.front.desk.shelf (W) k x)
    (open₀ : exposed h.front.desk.shelf (W) k x) :
    ∃r,Pivot h.front.desk.shelf (W) k r ∧ ¬exposed h.front.desk.shelf (W) k r := by
  have index:=p.stored _ old.key
  have mx:=index.2 _ old.inside open₀
  obtain ⟨L,_,sl,_,f,mat,_⟩:=Slice.tracked (prior.main.stored _ old.key _ mx)
  have d:=Docket.originalContact a
  have ne:(T₀)≠x := by
    intro e
    have contact:=old.hit
    rw [e] at contact
    exact selfOut a contact
  have on : ParityBRUnique.holes L x (T₀):=⟨sl.ownTip old.key d,ne⟩
  obtain ⟨mr,other⟩:=mat.maps _ on
  have e:=mat.edge _ on
  have donor : Pivot h.front.desk.shelf (W) k (f (T₀)):=
    ⟨old.key,sl.inner _ mr,e.1,e.2⟩
  refine ⟨_,donor,fun rel=>other (index.1.autonomous (index.2 _ donor.inside rel) mx ?_)⟩
  have lev : H (W) (f (T₀))=H (W) x := by
    have h₁:=d.full donor;have h₂:=d.full old;grind only
  rw [lev]

#print axioms partitionEdge
#print axioms apartSide
#print axioms selfOut
#print axioms directOld
#print axioms wireCost
#print axioms silentPass
#print axioms secondDonor
end PortChart.Exit.Boundary
