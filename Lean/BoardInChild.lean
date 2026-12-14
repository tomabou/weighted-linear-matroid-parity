import BoardCohort
/-!
A dormant constituent's price tag is resident before the clock
moves, evaluated relative to its enclosing reserve q. The charged
child certificate no longer mentions the post-clock graph.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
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

open ForestChain
variable {δ : Lex P} {v : Roster} {z : Nat}
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "B" => (s.desk.s.g.block D)

structure InChild (h : Station sc u s w) (k : Nat) (key : Nat → Nat)
    (v : Roster) (z : Nat) : Prop where
  apart : v.stem ∉ v.ports
  active : ∃ i, i∈v.ports
  site : ∀ i,v.site i → i∈h.board.w.panel ∧ w.sets k i=true ∧
    i≠tip h.board.w k ∧ key i=z
  node : ∃ n : Node Nat s.desk.s.ls (fun j => s.desk.s.Own
      (s.desk.s.g.block (bud h.board.w k)) j ∧ key (2*j)=z),
    (∀ i, n.live i ↔ i∈v.ports) ∧ n.Normal s.desk.s.sign ∧
      n.Price sc (fun i=>s.desk.s.g.h i + w.q k) (-(s.desk.s.g.h v.stem + w.q k))

variable [Std.IsLinearOrder P] [OrderedAdd P]
include h mk pay

theorem nextInside (next : Station sc u (s.shift δ) (Next))
    (prior : TrueRate s.desk s.mark w) (price : w.q k+w.q k=δ+δ)
    (mi : i∈h.board.w.panel) (inside : w.sets k i=true) :
    BoardHeight.h next.board i = (A).g.h i + w.q k := by
  have axis := h.rowOrder.mem_iff.mpr mi
  obtain ⟨group,diff⟩ := (h.tagAll mk pay axis).mp inside
  have tag := h.flag mk pay
  have rate := (prior i axis _ ((congrArg s.mark group).trans tag.1)
    (by rw [tag.2];decide)).2 diff
  have sign : (A).g.role i=.minus := by rw [rate,tag.2];rfl
  rw [next.reservedPrice mk pay (prior.ticked h.escrow.toNetwork h.ports δ) axis group]
  change move ((A).g.role i) ((A).g.h i) δ=_
  rw [sign,move]
  grind

theorem InChild.release (next : Station sc u (s.shift δ) (Next))
    (same : l.desk=s.desk) (prior : TrueRate s.desk s.mark w) (price : w.q k+w.q k=δ+δ)
    (labels : InChild h k key v z) {q : Tiles} (keyed : q.key=key) :
    Child l next.board k q sc v z := by
  refine ⟨labels.apart,labels.active,?_,?_⟩
  · rw [keyed]; exact labels.site
  rw [same,keyed]
  obtain ⟨n,eq,normal,charge⟩ := labels.node
  refine ⟨n,eq,normal,?_⟩
  intro i mi
  obtain ⟨a,b,_⟩ := labels.site i (.inr ((eq _).mp mi))
  obtain ⟨c,d,_⟩ := labels.site v.stem (.inl rfl)
  rw [h.nextInside mk pay next prior price a b,h.nextInside mk pay next prior price c d]
  exact charge i mi

#print axioms nextInside
#print axioms InChild.release
end PortChart.Exit.Station
