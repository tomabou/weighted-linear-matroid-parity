import BoardDischarge
/-!
Exact tags and the same-child condition are derived using the
canonical split key. No additional covering condition on the relay
or external timetable is required.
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
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
local notation "K" => (dictionary s w k q pool)
local notation "Shaded" => (Desk.dim (Log.desk (l.openArm h.board k mk δ q pool r p xs)) (dictionary s w k q pool))
include h mk pay same u0 lay run

variable (top : Topology w) (even : u.m%2=0)
  (routes : Nat→List Nat)
  (canon : q.key=splitKey u w k)
  (c : Census h k q.key pool)


variable (family : Family h k l q pool)

variable (v : (l.openArm h.board k mk δ q pool r p xs).desk.Unsealed sc)
  {y : Nat}

variable (free : Free u s.desk s.mark)
  {line : Nat×Nat}
  (layout : pool=splitPool u w k routes)

local notation "Zed" => (Frontline.mk (Shaded) (Tag) (K))
variable (good : ParentReady h.board k)
  (faces : Faces q h.board.M pool) (wall : Cover h k q.key pool)
  (stock : SleepingStock s w)
  [Std.IsLinearOrder P] [OrderedAdd P]

omit mk pay same u0 run [Std.IsLinearOrder P] [OrderedAdd P] in
include family in
theorem enteredFamily : ∀ j∈q.units, Child l h.board k q sc (pool j) j := by
  intro j mj
  obtain ⟨old,nt,idx⟩ := lay.layout.anchor _ mj
  obtain ⟨axis,on⟩ := lay.reach _ old
  have v := family _ axis on (fun eq=>nt (eq.trans lay.stop.symm))
  rw [idx] at v
  exact v

include stock canon
omit lay run [OrderedAdd P] in
include p xs pool in
theorem actualIntact : Intact (l.before h.board δ) h.board k q := by
  have co : Cohort h k q.key := by
    rw [canon]
    exact h.cohortActual (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 stock.cab.top
  intro j mj diff nz i mi y my ii iy bi by0
  change (l.tick δ).desk.s.g.block i=(l.tick δ).desk.s.g.block D at bi
  change (l.tick δ).desk.s.g.block y=(l.tick δ).desk.s.g.block D at by0
  rw [same] at bi by0
  have positive : 0<w.q j := by
    have nn := h.escrow.ledger.nonneg j mj
    change w.q j≠0 at nz
    grind
  have blank := (h.escrow.marks _ _ (h.flag mk pay).1).2.2 j mj
  have inside : w.sets k i=true := (h.tagAll mk pay (h.rowOrder.mem_iff.mpr mi)).mpr
    ⟨bi,fun e=>Bool.false_ne_true (blank.symm.trans (e ▸ ii))⟩
  have inside' : w.sets k y=true := (h.tagAll mk pay (h.rowOrder.mem_iff.mpr my)).mpr
    ⟨by0,fun e=>Bool.false_ne_true (blank.symm.trans (e ▸ iy))⟩
  exact co j mj diff positive i mi y my inside inside' ii iy

include family good faces in
theorem actualPartial : Partial
    ((l.before h.board δ).openArm h.board k mk δ q pool r p xs).desk sc := by
  have paid := h.actualIntact (pool:=pool) (xs:=xs) (p:=p) mk pay same u0 canon stock
  exact run.partialState u0.priced lay good paid faces
    (fun j mj=>u0.child (h.enteredFamily lay family _ mj))

#print axioms enteredFamily
#print axioms actualIntact
#print axioms actualPartial
end PortChart.Exit.Station
