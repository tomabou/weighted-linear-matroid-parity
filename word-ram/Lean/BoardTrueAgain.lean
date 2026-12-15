import BoardRemark
/-!
After an actual split, all exposed idle and reverse blocks again
carry correct raw prices at every site. Every listed gate price
is the value on the ledger with the retired zero-price key erased.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
local notation "Tag" => (remarks l D s.mark q pool children)
include same u0 lay run

theorem trueAgain (prior : TrueRate s.desk s.mark w) (f : Faces q h.board.M pool) :
    TrueRate (Z).desk (Tag) (forgetKey w k) := by
  intro i mi d tag rate
  have child := (u0.activePanel (p:=p) (xs:=xs) (q:=q) (pool:=pool)).mem_iff.mp mi
  have axis : i∈l.desk.shelf.axes := u0.chart.axes.mem_iff.mpr (insidePanel u0.br.toExt child)
  have fee : (Z).desk.s.g.h i=(l.tick δ).desk.s.g.h i :=
    congrFun (Thread.heights (s:=l) (b:=h.board) (m:=mk) (δ:=δ)
      (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)) i
  have price := BoardHeight.extend u0.br child
  by_cases center : l.desk.s.g.block i=l.desk.s.g.block D
  · refine ⟨fee.trans ((u0.center _ axis center).symm.trans price),?_⟩
    rw [Thread.status (s:=l) (b:=h.board) (m:=mk) (δ:=δ) (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs) (i:=i),ite_eq_left center,remarks,ite_eq_right (by omega : ¬l.offset + q.key i < l.offset)] at tag
    simp only [Nat.add_sub_cancel_left,Bool.and_eq_true,decide_eq_true_eq] at tag
    split at tag
    next flags =>
      obtain ⟨_,loc,equal⟩ := flags
      have root := Option.some.inj tag
      subst d
      exact u0.oriented lay run f center loc rfl equal rate
    contradiction
  have info := h.remarked (children:=children) mk u0 lay run i axis center
  have oldTag : s.mark ((A).g.block i)=some d := by rw [←same];exact info.2.symm.trans tag
  obtain ⟨live,eq,_⟩ := h.escrow.marks _ _ oldTag
  have member : i∈s.desk.shelf.axes := by rw [←same];exact axis
  rw [←same] at live eq
  have away : l.desk.s.g.block d ≠ l.desk.s.g.block D := fun e=>center (eq.symm.trans e)
  have unchanged : (Z).desk.s.g.role d=(A).g.role d := by
    rw [←same];exact (u0.original lay run live away).2.1
  have before : (A).g.role d≠.minus := fun e=>rate (unchanged.trans e)
  obtain ⟨raw,rev⟩ := prior i member d oldTag before
  rw [fee,same]
  refine ⟨raw.trans price,?_⟩
  intro diff
  rw [unchanged,info.1]
  have keep := rev diff
  rw [←same] at keep ⊢
  exact keep

#print axioms trueAgain
end PortChart.Exit.Station
