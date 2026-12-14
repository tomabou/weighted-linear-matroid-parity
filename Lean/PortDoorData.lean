import PortDoorPeel
import BoardChronicleTiles
import PortEpochDoorPage
import PortOwnerFloor
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}
open PortEpoch.Physical.Sparse (requestDoor lookup)
open PortController (grand)
open Reopen.Gauge.Heritage (Child)
open Chronicle (tileRequest)
open Reopen (H cabin)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {δ : Lex P}
  {a : RoundState sc u s w routes storage} {l₀ : Log F P} {p₀ : Pocket F P}
  {u₀ d₀ : Nat}
local notation "TQ" => tileRequest u s w routes storage k
local notation "L₀" => requestDoor s w storage k
local notation "D₀" => w.stalk k
local notation "Y" => s.desk.s.entry (D₀)
local notation "T" => w.tip k
theorem slice (p : RoundInvariant sc u s w routes storage) (m : k∈w.cs)
    (pay : w.falling s.desk s.mark k=true) : Slice u s w k (L₀) := by
  have h:=p.mounted.st
  have marks : s.mark (s.desk.s.g.block (w.stalk k))=some (w.stalk k):=(h.flag m pay).1
  have plus : s.desk.s.g.role (w.stalk k)=.plus:=(h.flag m pay).2
  have prev:= (h.returning m pay).1
  have enter:=h.armed.ready.live.book.entrance plus prev
  have mb:= (congrArg s.mark enter.2).trans marks
  obtain ⟨m₀,eq₀⟩:=lookup (i:=Y) h.escrow.toNetwork h.ports mb
  have occKey:=p.prior.main.member (Y) (w.stalk k) (.inl enter.1) mb
    (h.entryDistinct plus prev) _ m₀ eq₀
  obtain ⟨vol,_,axis⟩:=p.prior.main.stored _ m₀ _ occKey
  have z : Slice u s w (PortEpoch.Physical.Sparse.locate s w (Y)) (indexWords s w storage (Y)) := Slice.ofVolume vol axis
  have eq : (L₀)=indexWords s w storage (Y) := (signedNotes.reversed marks _).1
  have id:=Slice.oneMark h m m₀ (PortOwnerView.direction w k)
    (show Slice.Mark w _ (w.stalk k) by have q:=PortOwnerView.direction w (PortEpoch.Physical.Sparse.locate s w (Y)); exact (Or.imp (fun e=>eq₀.trans e) (fun e=>eq₀.trans e) q))
  rw [←id] at z
  rw [eq]
  exact z

theorem layout (old:RoundState.Release a l₀ δ u₀ d₀ k p₀) (event:RoundState.Trigger a δ)
    (same:l₀.desk=s.desk) :
    Door a.mounted.st k (L₀) ∧ (TQ).Layout (w.wires s.desk) ∧
    Carriers a.mounted.st k := by
  have h:=a.mounted.st
  have mk:=old.mature.1
  have pay:=old.mature.2.1
  have stock:=a.mounted.stock
  have words:=(a.prior.main.read h.escrow.toNetwork h.ports).words
  obtain ⟨v,all⟩:=h.throughSigned mk pay stock.cab words
  have next:=h.advance event.closed event.timed event.pos
  obtain ⟨_,_,clean,cal⟩ := h.paidRefresh same stock.cab stock.vault stock.prior
    event.closed event.timed event.pos mk pay old.mature.2.2
  have paid:=h.paidStock next stock
  have newPlan : KeyPlan next.refreshed k (splitKey u w k) (splitPool u w k routes) :=
    next.refreshed.planActual (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
      mk pay a.even routes clean cal paid.cab.top
  have plan:=h.originalPlan mk pay next newPlan
  have parts:=h.structuralParts mk pay v plan all.real all.saved stock.mass
  have word : ∀ S, (w.wires s.desk).pos (fun i=>S i=true) → ParitySenderCuts.Odd S (L₀) := by
    rintro S ⟨j,mj,pos,eq⟩
    have eq₁ : S=w.sets j := by funext x;exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun eq x))
    exact eq₁.symm ▸ v.odd j mj pos
  have lay:=parts.layout v.nd v.gate v.terminal v.diff word v.mate
  refine ⟨v,lay,?_⟩
  intro i mi active ax
  have acts:=next.refreshed.carriers (q:=(TQ)) (pool:=splitPool u w k routes) (xs:=[]) (p:=0)
    mk pay a.even clean cal paid.cab.top
  rcases acts i mi active ax with flat|⟨j,n⟩
  · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
  exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩

#print axioms slice
#print axioms layout
end PortChart.Exit.Doorway
