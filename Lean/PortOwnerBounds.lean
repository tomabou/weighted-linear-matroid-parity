import PortOwnerHanded

set_option linter.deprecated false
/-! The cap selector and physical support decoder supply the whole arm. All bounds come from the actual thread and live axes, not an itinerary oracle. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart.Exit (Ports Plain Station graph Topology)
open PortChart.Exit.Reopen (Shell bud tip headKey block marker cabin cabin_iff Top)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortChart.Exit.Station (forgetKey)
open ParityConnectGate (Below Laminar)
variable {V C p : Nat} {g g₁ : Shelf F} {s : Frontline F P}
variable [Field F] [DecidableEq F]
open BoardCalendar (Log Calibration)
open BoardWalk (Tiles Legs)
open ForestLine.Executable (Roster)
open PortChart.Exit (Turnstile)
open PortChart.Exit.Station (dictionary remarks occupied)
variable [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {δ : Lex P} {z : Log F P} {q : Tiles} {xs : Legs}
  {r b : Nat} {pool : Nat→Roster}

variable (h : Station sc u s w) (mk : k∈w.cs)
  (pay : w.falling s.desk s.mark k=true)
  (same : (z.tick δ).desk=s.desk)
  (cal : Calibration z h.board k r b mk sc δ)

local notation "Z" => (z.openArm h.board k mk δ q pool r p xs)
local notation "Y" => (Desk.dim (Log.desk (Z)) (dictionary s w k q pool))
local notation "D" => (RebuildMove.bud h.board.w k)
local notation "B" => (s.desk.s.g.block D)
local notation "T" => (remarks z D s.mark q pool (occupied w k q.key))
local notation "A" => (Frontline.mk (Y) (T) (dictionary s w k q pool))
local notation "W" => (forgetKey w k)
local notation "ρ" => (splice s.desk d.s.g.block (picked (Y) (T)) (B))


namespace Arm
open BoardCalendar (Thread Inside Driven)
open PortChart.Exit.Station (splitKey splitPool Backed)
open ParityGuard (Role)
open PortSeat (Hooks)
variable {graph₀ : ParityBR.Graph Nat} {arrival : Nat} {row : Nat→Nat} {routes : Nat→List Nat}
variable (lay : Inside q graph₀ h.board k b)
  (arm : Thread (z.before h.board δ) h.board k b r mk sc δ q pool arrival p xs)
  (key : q.key=splitKey u w k) (pack : pool=splitPool u w k routes)


open PortChart hiding physical
open PortGauge.Trim.Yard (vault)
open PortSeat (handle)
open Page (Sources)
variable {S γ : Nat} {f past : Nat→Nat}
local notation "Task" => (Page.hand x u.n R S r γ p xs w k f)
local notation "Row" => (readAt x (physical u.n) (vault u.n R) w k)
local notation "Num" => (names (Y) (ρ) (T))

open BoardWalk (keys Route)
open BoardCalendar (itinerary)

structure Limits (N r p : Nat) (xs : Legs) : Prop where
  first : r<N
  last : p<N
  all : ∀i j,(i,j)∈xs→i<N ∧ j<N
  short : xs.length≤N

include h mk same cal lay arm
theorem limits (bound : ∀i∈s.desk.shelf.axes,i<N) :
    Limits N r p xs:=by
  have old : ∀i∈z.desk.shelf.axes,i<N:=by
    intro i hi
    apply bound
    rw [←same]
    exact hi
  have low:=old r (cal.old.live (cal.neg.parent cal.old).1)
  have term (i j : Nat) (v : Driven q pool i j) : i<N:=
    old _ (cal.chart.axes.mem_iff.mpr
      (lay.reach _ (Tiles.listed.mp (lay.layout.pairFacts v.1).1).1).1)
  obtain ⟨i,_,end₀⟩:=arm.route.last
  have sub : keys q.key xs ⊆ (List.range N).map q.key:=by
    intro t ht
    obtain ⟨⟨a,b⟩,mem,rfl⟩:=List.mem_map.mp ht
    exact List.mem_map.mpr ⟨a,List.mem_range.mpr (term _ _ (arm.route.member mem)),rfl⟩
  refine ⟨low,term _ _ end₀.swap,?_,?_⟩
  · intro a b m
    exact ⟨term _ _ (arm.route.member m),term _ _ (arm.route.member m).swap⟩
  simpa only [keys,List.length_map,List.length_range] using FiveScanCost.capacity arm.unique sub

omit h mk same cal lay arm in
theorem legLength {a₀ : RebuildLive.State F (Lex P)} (q : Tiles) (i j k : Nat) (m : k∈a₀.w.keys) :
    (itinerary q a₀ k i j m).length=q.run.length:=by
  unfold itinerary
  dsimp only
  split
  · rfl
  simp [Route.flipped]

#print axioms limits
#print axioms legLength

end Arm

end PortOwnerView

