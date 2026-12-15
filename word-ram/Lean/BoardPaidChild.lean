import BoardPaidRefresh
import BoardArmRead
/-!
A latent child's tag uses the old *ledger* plus the old enclosing
price, not the velocity of a possibly hidden coordinate. This charged
price exactly equals the post-depletion height, without any hypothesis
on the sign or visibility of that child while dormant.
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

open Pulse
open ParityShieldPort (depth)
variable {δ : Lex P} {v : Roster} {z : Nat}
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "B" => (s.desk.s.g.block D)

variable [Std.IsLinearOrder P] [OrderedAdd P]
include h mk pay

theorem trueInside (next : Station sc u (s.shift δ) (Next))
    (price : w.q k+w.q k=δ+δ)
    (mi : i∈h.board.w.panel) (inside : w.sets k i=true) :
    BoardHeight.h next.board i = BoardHeight.h h.board i + w.q k := by
  have axis := h.rowOrder.mem_iff.mpr mi
  obtain ⟨group,diff⟩ := (h.tagAll mk pay axis).mp inside
  have flag := h.flag mk pay
  have key : s.mark ((A).g.block i)=some D := (congrArg s.mark group).trans flag.1
  have n := h.escrow.toNetwork
  obtain ⟨l,m,mask,changeQ,static⟩ := h.ports.owner n key δ
  have rest : ∀ r∈w.cs,r≠l→w.sets r i=true→(Next).q r=w.q r :=
    fun _ mr ne on=>static _ mr ne (n.atKey mr on)
  change w.p i + velocity s.desk s.mark δ i - depth w.sets (Next).q w.cs i =
    w.p i - depth w.sets w.q w.cs i + w.q k
  rw [amount_depth,amount_depth,amount_one n.unique m rest changeQ]
  have yes := (mask _ axis).mpr ⟨rfl,diff⟩
  simp only [velocity,key,ite_eq_right diff,yes,↓reduceIte,flag.2,move]
  grind

theorem ledgerChild (next : Station sc u (s.shift δ) (Next))
    (same : l.desk=s.desk) (price : w.q k+w.q k=δ+δ)
    (labels : InChild h.refreshed k key v z) {q : Tiles} (keyed : q.key=key) :
    Child (l.before next.board δ) next.board k q sc v z := by
  refine ⟨labels.apart,labels.active,?_,?_⟩
  · rw [keyed];exact labels.site
  change ∃ n : ForestChain.Node Nat l.desk.s.ls
      (fun j => l.desk.s.Own (l.desk.s.g.block D) j ∧ q.key (2*j)=z),
    (∀ i, n.live i ↔ i ∈ v.ports) ∧ n.Normal l.desk.s.sign ∧
      n.Price sc (BoardHeight.h next.board) (-BoardHeight.h next.board v.stem)
  rw [same,keyed]
  obtain ⟨n,eq,normal,charge⟩ := labels.node
  refine ⟨n,eq,normal,?_⟩
  intro i mi
  obtain ⟨a,b,_⟩ := labels.site i (.inr ((eq _).mp mi))
  obtain ⟨c,d,_⟩ := labels.site v.stem (.inl rfl)
  rw [h.trueInside mk pay next price a b,h.trueInside mk pay next price c d]
  exact charge i mi

#print axioms trueInside
#print axioms ledgerChild
end PortChart.Exit.Station
