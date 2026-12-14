import BoardSplitShield
/-!
The normalized charge ledger and every scheduled cap are unchanged
by suppressing hidden idle labels. Every marked stem is advertised,
or belongs to an active block.
-/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardCalendar
variable {F P : Type} [Field F] [IntModule P] [LE P]
  {u : Input F P} {a : Desk F P} {mark : Nat→Option Nat} {w : Books P}
  {pool : Nat→Roster} {sc : Scalars P}

theorem Escrow.shaded [DecidableLE P] (h : Escrow sc u a mark w) : Escrow sc u (a.dim pool) mark w :=
  ⟨⟨h.layout,⟨h.loc.scope,h.loc.block⟩,h.unique,h.whole,h.inner,h.real,h.own,h.marks⟩,
   h.ff,h.due,⟨h.ledger.nonneg,h.ledger.bare,h.ledger.prices,h.ledger.dual⟩,
   fun _ m idle=>h.passive _ m (Desk.dimIdle.mp idle).1⟩

theorem Ports.shaded (h : Ports a mark w) (v : a.Unsealed sc)
    (stems : ∀ i d, mark i=some d → (a.dim pool).s.g.role d=a.s.g.role d) :
    Ports (a.dim pool) mark w := by
  refine ⟨h.cover,h.top,?_⟩
  intro k d label i mi addr diff visible
  rw [stems k d label]
  rcases visible with cand|idle
  · obtain ⟨x,sx,eq⟩ := v.active _ cand
    have safe : a.s.g.role i≠.idle := fun e=>v.idle _ mi e x sx eq
    exact (Desk.dimVisible (.inl safe)).trans (h.sweep _ _ label _ mi addr diff (.inl cand))
  have old := Desk.dimIdle.mp idle
  exact (Desk.dimVisible (.inr old.2)).trans (h.sweep _ _ label _ mi addr diff (.inr old.1))

end PortChart.Exit

namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))
include h mk pay same u0 lay run


theorem shadedView : SplitView h k mk (Shaded) (Tag) := by
  have a := h.view (children:=occupied w k q.key) mk same u0 lay run
  exact ⟨a.matrix,fun _ mi out=>⟨h.oldRole mk pay same u0 lay run mi out,(a.retained _ mi out).2⟩⟩

theorem stemRole (c : Census h k q.key pool) (label : (Tag) i=some d) :
    (Shaded).s.g.role d=(Z).desk.s.g.role d := by
  rcases h.readName same label with ⟨_,away,old⟩|⟨j,here,_,root⟩
  · obtain ⟨md,eq,_⟩ := h.escrow.marks _ _ old
    have out : (A).g.block d≠B := fun e=>away (eq.symm.trans e)
    exact (h.oldRole mk pay same u0 lay run md out).trans (h.visibleOutside mk same u0 lay run md out).symm
  obtain ⟨md,idx,_⟩ := h.splitMarks (xs:=xs) (p:=p) mk pay same u0 c label
  obtain ⟨on,name⟩ := (h.insideIndex mk pay same u0 md).mp (idx.trans here)
  apply Desk.dimVisible
  right
  rw [dictionary,ite_eq_left on,name]
  exact .inl root.symm

theorem shadedPorts (c : Census h k q.key pool) (f : Faces q h.board.M pool)
    (v : (Z).desk.Unsealed sc) :
    Ports (Shaded) (Tag) (forgetKey w k) :=
  (h.portsAgain mk pay same u0 lay run c f).shaded v
    (fun _ _ label=>h.stemRole mk pay same u0 lay run c label)

#print axioms Escrow.shaded
#print axioms shadedView
#print axioms shadedPorts
end PortChart.Exit.Station
