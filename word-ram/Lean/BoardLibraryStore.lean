import BoardLibrary
import BoardLibraryMask
/-! All nested words survive a top-level erasure at the same addresses.
Only the dormant mark table changes; the cut quota restrictions are
transported on each recorded rectangle by the identity permutation. -/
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

open Reopen.Gauge (Positioned PositionedAll PositionFrame Docket)
open Reopen.Gauge.Heritage (Child)
open Reopen.Gauge.Spine (depths)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {a0 : ForestLine.Executable.Shelf F}

open ParityBRUnique (holes)
open ParityGuard (Outside)
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {i' j' : Nat} {new : Frontline F P} {storage : Nat→Nat→List Nat}
  (cab : Cabinet s w) (both : Double s.desk.shelf w)
  (zero : w.q k=0)
  (matrix : new.desk.shelf.M=(retired h.board k mk).M)
  (net : Network u new.desk new.mark (forgetKey w k))
local notation "Rest" => (forgetKey w k)
local notation "N" => (Books.wires (forgetKey w k) new.desk)


include h mk pay cab both zero matrix net
variable (old : Library u s w routes storage)
include old
theorem recordsAfter (mj : j∈w.cs.erase k) (mi : i∈routes j) :
    Volume u new.desk (Rest) i ((Rest).stalk j) (storage j i) ∧
    Occupies u (Rest) ((Rest).stalk j :: storage j i) ∧
    ∀x∈storage j i,(Rest).sets j x=true := by
  obtain ⟨v,occ,inn⟩ := old.stored _ (List.mem_of_mem_erase mj) _ mi
  refine ⟨⟨v.here,v.nd,?_,?_,v.real,?_,h.coreUnique mk pay cab both zero matrix mj inn v.only⟩,?_,inn⟩
  · intro x m
    exact net.loc.scope _ mj _ (inn _ m)
  · intro x m
    exact net.loc.block _ mj x i (inn _ m) (inn _ v.here)
  · intro l m
    exact v.saved l (List.mem_of_mem_erase m)
  intro x m
  obtain ⟨a,b,c,d⟩ := occ _ m
  exact ⟨a,b,c,fun l ml=>d l (List.mem_of_mem_erase ml)⟩

#print axioms recordsAfter
end PortChart.Exit.Station
