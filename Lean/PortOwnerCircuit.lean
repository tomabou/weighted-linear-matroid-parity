import PortOwnerSeats
/-! An actual openArm transaction satisfies the bounded-seat reconstruction hypotheses. New owner owners of all surviving interior axes occur in the scanned set. -/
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


variable {row : Nat→Nat} {owner : Nat→Nat}
structure Circuit (u : Input F P) (a a₁ : Desk F P) (ms₁ : Nat→Option Nat)
    (w : Books P) (k N : Nat) (row owner : Nat→Nat) : Prop
    extends Geometry u a.shelf a₁.shelf w k N row where
  reps : Reps a₁ owner
  stable : ∀i∈a₁.shelf.axes,∀j∈a₁.shelf.axes,a₁.s.g.block i=a₁.s.g.block j →
    (w.sets k i=true ↔ w.sets k j=true)
  addr : ∀i∈a₁.shelf.axes,w.sets k i=true →
    owner i=unpack i (row i) ∧ code (ms₁ (a₁.s.g.block i))=row i

theorem Circuit.contains (c : Circuit u a a₁ ms₁ w k N row owner)
    (mi : i∈a₁.shelf.axes) (on : w.sets k i=true) : 2*owner i∈seats N w k row := by
  have m:=c.reps.active i mi
  have o:=(c.stable _ m _ mi (c.reps.owns _ mi)).mpr on
  have e:=(c.reps.fixed mi).symm.trans (c.addr _ m o).1
  exact selection.mpr ⟨c.small _ (c.subset m),congrArg (2*·) e,fun h=>c.gone (h ▸ m),o⟩

theorem Circuit.own (c : Circuit u a a₁ ms₁ w k N row owner)
    (p : i∈seats N w k row) : 2*owner i=i := by
  have z:=selection.mp p
  rw [(c.addr _ (c.axis p) z.2.2.2).1]
  exact z.2.1.symm

def readAt (x : Ctrl F P) (N V : Nat) (w : Books P) (k i : Nat) :=
  x.index (layer V N (w.link k).1+i)

include h mk pay same cal
theorem circuit (e : AwakeView s.desk d s.mark ds)
    (app : Turnstile sc u (A) (W)) (top : Topology w) (even : u.m%2=0)
    (paired : Paired w) (bound : ∀i∈s.desk.shelf.axes,i<N) (f : Floor x N R V w) :
    Circuit u s.desk (Y) (T) w k N (readAt x N V w k) (ρ) := by
  have change₀:=released (q:=q) (pool:=pool) (xs:=xs) (p:=p) h mk same cal
  have geo : Shell u s.desk.shelf w:=
    ⟨h.armed.ready.table,h.escrow.layout,top,h.escrow.own,h.escrow.real⟩
  have own:=rebind h mk same cal e.ghost even paired app
  have inside (i : Nat) (mi : i∈(Y).shelf.axes) : w.sets k i=true ↔ s.desk.s.g.block i=(B) :=
    h.slotAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay cal mi
  have live (i : Nat) : i∈(Y).shelf.axes ↔ i∈s.desk.shelf.axes ∧ ¬RebuildGeometry.slot h.board.w k i :=
    h.hereAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk cal
  refine ⟨⟨geo,h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same cal top,
    fallingTop geo h.escrow.toNetwork mk pay,h.escrow.unique,even,bound,change₀.subset,?_,?_,
    fun i hi=>f.cells k mk i hi⟩,own.reps,?_,?_⟩
  · intro i on off
    refine (live i).mpr ⟨h.escrow.loc.scope _ mk _ on,?_⟩
    intro z
    have ne : i≠bud w k:=fun h=>Bool.false_ne_true ((geo.exclusive mk).1.symm.trans (h ▸ on))
    change i=(w.link k).1 ∨ i=(w.link k).2 at z
    unfold bud at ne
    unfold tip at off
    split at ne <;>grind only
  · intro present
    exact ((live _).mp present).2 (RebuildMove.tipSlot h.board.w k)
  · intro i mi j mj eq
    rw [inside _ mi,inside _ mj]
    exact change₀.zone mi mj eq
  intro i mi on
  have z:=rowRead h mk pay same cal e.ghost app top f mi (bound _ (change₀.subset mi))
  dsimp only at z
  rw [ite_eq_left on,ite_eq_left on] at z
  exact z

#print axioms circuit
#print axioms Circuit.contains

end PortOwnerView

