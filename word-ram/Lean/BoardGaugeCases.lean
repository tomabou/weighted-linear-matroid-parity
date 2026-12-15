import BoardDouble
import PortChartGaugeSettled
/-!
Physical carrier of an interior coordinate. This is a purely geometric
test independent of the prices, the parent clock and the selected relay.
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

open Reopen.Gauge (Settled ancestorPay start place exposed)
open Reopen (H cabin headKey)
open ParityShieldPort (depth)
open ForestChain
open ForestLine (coeff)
variable {z x : Nat}

structure HeadCase (u : Input F P) (w : Books P) (k i j : Nat) : Prop where
  key : j∈w.cs.erase k
  owned : cabin w j i=true
  home : ∀ y,cabin w j y=true → w.sets k y=true ∧ y≠w.tip k ∧
    splitKey u w k y=grand u+j
  clear : ∀ z∈w.cs.erase k,w.sets z (w.stalk j)=false

structure PlainCase (u : Input F P) (w : Books P) (k i : Nat) : Prop where
  small : i/2<grand u
  keys : ∀y,y/2=i/2 → splitKey u w k y=i/2
  bare : ∀j∈w.cs.erase k, w.sets j i=false

def Carriers (h : Station sc u s w) (k : Nat) :=
  ∀ i∈h.board.w.panel,w.sets k i=true → i≠tip h.board.w k →
    PlainCase u w k i ∨ ∃j,HeadCase u w k i j

include h mk pay
theorem unowned (mj : j∈w.cs.erase k) (on : cabin w j i=true) :
    i∈s.desk.shelf.axes ∧ ¬slot h.board.w k i := by
  have old := List.mem_of_mem_erase mj
  rcases Reopen.cabin_iff.mp on with inside|e
  · refine ⟨h.escrow.loc.scope _ old _ inside,?_⟩
    intro contact
    have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 _ old
    have off := h.atTip mk pay mj
    have no : i≠D := fun same => Bool.false_ne_true (blank.symm.trans (same ▸ inside))
    have nt : i≠T := fun same => Bool.false_ne_true (off.symm.trans (same ▸ inside))
    change i=(w.link k).1 ∨ i=(w.link k).2 at contact
    change i≠w.stalk k at no
    change i≠w.tip k at nt
    unfold Books.stalk at no
    unfold Books.tip at nt
    split at no <;> grind
  subst i
  exact ⟨(h.escrow.stalk old).1,RebuildGateGeometry.notOwn (w:=h.board.w) mk old
    (h.escrow.unique.mem_erase_iff.mp mj).1 (RebuildMove.budSlot _ j)⟩

variable {q : Tiles} {xs : Legs} (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (top : Topology w)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "Rest" => (forgetKey w k)
include same u0 top even q xs pool p
theorem carriers : Carriers h k := by
  have v := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  intro i mi on nt
  have live : i∈(Z).desk.shelf.axes :=
    (h.hereAfter mk u0).mpr ⟨h.rowOrder.mem_iff.mpr mi,h.under mk pay on nt⟩
  cases head : headKey (Rest) i with
  | none =>
    have lt := v.freeBound even live head
    refine .inl ⟨lt,?_,?_⟩
    · intro y e
      rw [splitKey,Reopen.block,v.byPair even lt e,head,e]
    intro j mj
    exact Bool.eq_false_iff.mpr (fun m=>
      (List.find?_eq_none.mp head _ mj) (Reopen.cabin_iff.mpr (.inl m)))
  | some j =>
    obtain ⟨mj,inh⟩ := v.headKey_iff.mp head
    refine .inr ⟨j,mj.1,inh,?_,fun _ m=>v.outside mj m⟩
    intro y here
    have place : y∈(Z).desk.shelf.axes :=
      (h.hereAfter mk u0).mpr (h.unowned mk pay mj.1 here)
    exact ⟨h.cabinIn mk pay u0 mj.1 inh on place here,
      fun e=>(h.unowned mk pay mj.1 here).2 (e.symm ▸ RebuildMove.tipSlot _ k),
      (v.blockAt even place).mpr (v.headKey_iff.mpr ⟨mj,here⟩)⟩

#print axioms unowned
#print axioms carriers
end PortChart.Exit.Station
