import BoardRelayMounted
/-!
The canonical grouping information belongs to the old board; it is
inferred from the paid board by forgetting its clock. In particular
it does not depend on any matching or route chosen after payment.
-/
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
open PortController
variable {δ : Lex P} 
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

structure KeyPlan (h : Station sc u s w) (k : Nat) (key : Nat→Nat) (pool : Nat→Roster) : Prop where
  census : Census h k key pool
  group : Cohort h k key
  pair : ∀ i∈h.board.w.panel, w.sets k i=true → i≠tip h.board.w k →
    occupied w k key (key i)=false →
    ∃ e∈graph u,(pool (key i)).stem=e.1 ∧ e.1≠e.2 ∧
      ∀ y, key y=key i ↔ y=e.1 ∨ y=e.2

include h mk pay
theorem under (on : w.sets k i=true) (nt : i≠T) :
    ¬RebuildGeometry.slot h.board.w k i := by
  have nb : i≠D := by
    intro e
    have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ mk
    exact Bool.false_ne_true (blank.symm.trans (e ▸ on))
  intro conflict
  change i=(w.link k).1 ∨ i=(w.link k).2 at conflict
  change i≠w.stalk k at nb
  change i≠w.tip k at nt
  unfold Books.stalk at nb
  unfold Books.tip at nt
  split at nb <;> grind

variable {q : Tiles} {xs : Legs} (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (top : Topology w)

include same u0 top even q xs pool p in
theorem planActual : KeyPlan h k (Key) (Pack) := by
  refine ⟨h.censusActual (q:=q) (pool:=pool) (p:=p) (xs:=xs)
      mk pay same u0 top even routes,
    h.cohortActual (q:=q) (pool:=pool) (p:=p) (xs:=xs) mk same u0 top,?_⟩
  intro i mi inside off empty
  have axis := (h.hereAfter (q:=q) (pool:=pool) (p:=p) (xs:=xs) mk u0).mpr
    ⟨h.rowOrder.mem_iff.mpr mi,h.under mk pay inside off⟩
  obtain ⟨id,lt,f⟩ := h.plainHead mk pay same u0 top even axis inside empty
  refine ⟨_, PortLaunch.fullPair even lt,?_,by change 2*(i/2)≠2*(i/2)+1;omega,?_⟩
  · rw [splitPool,id,ite_eq_left lt]
    rfl
  intro y
  rw [f]
  change y/2=i/2 ↔ y=2*(i/2) ∨ y=2*(i/2)+1
  omega

#print axioms under
#print axioms planActual
end PortChart.Exit.Station
