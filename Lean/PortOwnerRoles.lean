import PortOwnerSignals
/-! Logical and physical raw sender headers coincide. On an unvisited unit no stale header is exposed. -/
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


def Header (a : Desk F P) (i : Nat) (found : Option (Nat×Nat)) : Prop :=
  match found with
  | none=>a.s.g.role i≠.plus
  | some (l,g)=> a.s.prev (a.s.g.block i)=some l ∧ a.s.gate (a.s.g.block i)=g

include h mk pay same cal lay arm key pack
theorem identifies (geo : Geometry u s.desk.shelf (Y).shelf w k (physical u.n) row)
    (hist : Backed sc u s w routes) (cache : Hooks x u.n R w routes)
    (mi : i∈(Y).shelf.axes) (on : w.sets k i=true) :
    let d₀:=stem i (row i)
    let found:=probe d₀ r xs
    (Y).s.g.role i=stance i d₀ (row i) (bits x u.n R d₀ i) found ∧ Header (Y) i found := by
  dsimp only
  have center : s.desk.s.g.block i=(B):=
    (h.slotAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay cal mi).mp on
  have legs : ∀a b,(a,b)∈xs→Driven q pool a b:=fun _ _ h=>arm.route.member h
  have st:=stemFact geo mi on key pack
  have flag:=flags geo mi on key pack (wires h mk pay hist geo) cache
  cases hit : probe (stem i (row i)) r xs with
  | none =>
    have bad:=probeNone legs st.1 hit
    have idle:=(h.dormant mk same cal lay arm center bad).1
    have rule : (dictionary s w k q pool i).site i ↔
        i=stem i (row i) ∨ eligible i (stem i (row i)) (row i)
          (bits x u.n R (stem i (row i)) i) := by
      rw [dictionary,ite_eq_left on,Roster.site,st.1,flag]
    refine ⟨?_,fun yes=>by have g:=Desk.dimPlus.mp yes;rw [idle] at g;contradiction⟩
    change (Desk.dim (Z).desk (dictionary s w k q pool)).s.g.role i=_
    simp only [Desk.dim,idle,stance]
    split <;> split <;> grind only
  | some pair =>
    obtain ⟨root,gate⟩:=pair
    have placed:=arm.placed
    rw [Log.tintOpen (b:=h.board) (m:=mk)] at placed
    obtain ⟨j,n,m,book,eq⟩:=probeHit legs placed.strip st.2 hit
    have good:=legs _ _ m
    have live:=lay.reach _ ((Tiles.listed.mp (lay.layout.pairFacts good.1).1).1)
    have other : z.desk.s.g.block gate=z.desk.s.g.block (D):=cal.neg.block _ live.1 live.2
    have bind : (Z).desk.s.g.block i=(Z).desk.s.g.block gate:=by
      rw [←same] at center
      change z.desk.s.g.block i=z.desk.s.g.block (D) at center
      rw [Thread.status (b:=h.board) (m:=mk),Thread.status (b:=h.board) (m:=mk),
        ite_eq_left center,ite_eq_left other,eq]
    refine ⟨?_,(congrArg (Z).desk.s.prev bind).trans book.parent,
      (congrArg (Z).desk.s.gate bind).trans book.input⟩
    have info:=book.states i bind
    have role:=(Desk.dimVisible (pool:=dictionary s w k q pool) (a:=(Z).desk)
      (i:=i) (.inl info.2.2))
    rw [role,stance]
    have ok:=info.1
    rw [eq,Roster.send,st.1] at ok
    split <;> split <;> cases z₀ : (Z).desk.s.g.role i <;>grind only

#print axioms identifies
end Arm

end PortOwnerView

