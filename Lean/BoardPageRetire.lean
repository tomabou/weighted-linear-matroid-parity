import BoardPageNext
import BoardLibraryPull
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
theorem realsAfter (old : RealBank u s w) : RealBank u new (Rest) := by
  intro j mj i mi on
  obtain ⟨L,atI,p,occ,only⟩ := old _ (List.mem_of_mem_erase mj) _ mi on
  refine ⟨L,atI,⟨p.nd,?_,p.inner,p.real,?_⟩,?_,
    h.coreUnique mk pay cab both zero matrix mj p.inner only⟩
  · intro x m
    exact net.loc.scope _ mj _ (p.inner _ m)
  · intro l m
    exact p.saved l (List.mem_of_mem_erase m)
  intro x m
  obtain ⟨a,b,c,d⟩ := occ _ m
  exact ⟨a,b,c,fun l ml=>d l (List.mem_of_mem_erase ml)⟩

#print axioms realsAfter
end PortChart.Exit.Station
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
open ForestLine.Executable.Desk (Response)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout}

variable {storage : Nat→Nat→List Nat}

namespace Pocket

local notation "C" => (conduit r xs)
local notation "V" => (put z mark pool w kids xs r p t d routes)
local notation "Pre" => (Frontline.mk z.desk mark pool)


theorem shelved (old : Archive u (Pre) w routes storage)
    (app : Turnstile sc u (Pre) w) (tree : Fork app.corner.family r p (C))
    (off : ParityGuard.Outside z.desk.s.g r p) (paid : UnderPaid (Pre) w (C))
    (fr : Signal z.desk r p → z.desk.shelf.Fresh (z.desk.tag (C) t d)) :
    Archive u (V).result.front (V).result.book (V).pages
      (shelve (Pre) w xs r p t storage) := by
  unfold put Settlement.done shelve
  split
  next yes =>
    simp only [↓reduceIte]
    rw [Log.mustFold,decide_eq_true_eq] at yes
    have done := (app.fold tree Log.closedStem (fr yes) off yes.1).1
    exact old.forced app yes tree Log.closedStem off (fr yes) paid done.st done.stock.cab
  next no =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact old

#print axioms shelved
end Pocket
end PortChart.Exit
