import BoardLibraryStore
import BoardPositionRelay
/-! Interior words are reactivated from the key-indexed library, not
from the retiring book's visible-candidate array. This is essential
when the next child remains dormant. -/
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

open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false
variable [LT P] [Std.LawfulOrderLT P] [DecidableEq P]
  (seq : Along q graph0 pool g e p xs) (rig : Rigid q graph0 h.board)
local notation "Out" => (Log.shade (Z) (K))
open ParityGrowthFork ParityUnits

open PortController (grand)
local notation "Rest" => (forgetKey w k)
variable {storage : Nat→Nat→List Nat}


include h mk pay same u0 lay run
theorem reactivatedSite (play : InPlay (Shaded) i) (center : (A).g.block i=B) :
    (pool (q.key i)).site i := by
  rcases play with active|⟨live,idle⟩
  · by_cases yes : q.key i∈keys q.key xs
    · exact (h.visitedAt mk same u0 lay run center yes).1.mp active
    have empty := (h.dormant mk same u0 lay run center yes).2
    exact False.elim (Bool.false_ne_true (empty.symm.trans active))
  have named := (Desk.dimIdle.mp idle).2
  rw [dictionary,ite_eq_left ((h.slotAfter mk pay u0 live).mpr center)] at named
  exact named

omit lay run in
include even canon top in
theorem visibleName (app : Turnstile sc u (Zed) (Rest))
    (mi : i∈(Z).desk.shelf.axes)
    (tag : (Tag) ((Z).desk.s.g.block i)=some d) (ne : i≠d)
    (mj : j∈w.cs.erase k) (eq : d=w.stalk j) :
    q.key i=grand u+j := by
  let shell := h.shellAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk same u0 top
  have unowned := (app.escrow.marks _ _ tag).2.2
  have max : Reopen.Top (Rest) j := by
    refine ⟨mj,?_⟩
    intro b mb sub
    apply Classical.byContradiction
    intro diff
    have tr : (Rest).sets b (Reopen.bud (Rest) j)=true :=
      (shell.shared mj mb (Ne.symm diff)).trans (sub _ (shell.exclusive mj).2)
    have off := unowned b mb
    rw [eq] at off
    exact Bool.false_ne_true (off.symm.trans tr)
  obtain ⟨z,mz,link,scope⟩ := app.ports.top _ _ tag
  have sameKey : z=j := by
    have dz : RebuildGeometry.slot h.board.w z d := link
    have dj : RebuildGeometry.slot h.board.w j d := by
      rw [eq]
      exact RebuildMove.budSlot h.board.w j
    exact RebuildPrices.owner (w:=h.board.w) (List.mem_of_mem_erase mz)
      (List.mem_of_mem_erase mj) dz dj
  subst z
  rw [canon]
  exact (shell.blockAt even mi).mpr (shell.headKey_iff.mpr
    ⟨max,Reopen.cabin_iff.mpr (.inl ((scope _ mi).mpr ⟨rfl,ne⟩))⟩)

include even canon layout top
theorem libraryAfter (app : Turnstile sc u (Zed) (Rest))
    (cab : Cabinet s w) (both : Double s.desk.shelf w)
    (old : Library u s w routes storage) :
    Library u (Zed) (Rest) routes storage := by
  have mat : (Zed).desk.shelf.M=(retired h.board k mk).M := Thread.matrix
  refine ⟨fun j mj i mi=>h.recordsAfter mk pay routes cab both u0.br.zero mat
    app.escrow.toNetwork old mj mi,?_⟩
  intro i d play tag ne j mj eq
  have live : i∈(Z).desk.shelf.axes :=
    play.elim (fun p=>app.corner.bound i p) (fun p=>p.1)
  by_cases center : (A).g.block i=B
  · have named := h.reactivatedSite mk pay same u0 lay run play center
    have key := h.visibleName mk pay same u0 top even canon app live tag ne mj eq
    rw [layout,key,splitPoolAt] at named
    exact named.resolve_left (fun v=>ne (v.trans eq.symm))
  have oldaxis := ((h.hereAfter mk u0).mp live).1
  have off := h.preserved mk same u0 lay run oldaxis center
  have prior : InPlay s.desk i := by
    rcases play with can|⟨_,idle⟩
    · exact .inl (off.2.2.2.1.symm.trans can)
    exact .inr ⟨oldaxis,(h.oldRole mk pay same u0 lay run oldaxis center).symm.trans idle⟩
  have label : s.mark ((A).g.block i)=some d :=
    off.2.2.2.2.2.2.symm.trans ((congrArg (Tag) off.2.1.symm).trans tag)
  exact old.member i d prior label ne j (List.mem_of_mem_erase mj) eq

#print axioms reactivatedSite
#print axioms visibleName
#print axioms libraryAfter
end PortChart.Exit.Station
