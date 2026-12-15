import BoardMassJourney
/-!
The reattached shelf has an actual full feasible ledger, not merely
a list of candidate prices. Erasing a zero cap preserves all heights
on the surviving physical panel, including hidden idle points.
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
local notation "Tag" => (remarks l D s.mark q pool children)
include same u0 lay run

open ParityProgressWitness (height)
open ParityPivotDual (col)

omit same lay run in
theorem newSparse : (Z).desk.shelf.Sparse := by
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
  exact u0.priced.sparse (e:=g) (p:=r)

omit same lay run u0 in
theorem newLayout : (Z).desk.shelf.Layout (forgetKey w k).ds := by
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
  exact ⟨rfl,rfl⟩

omit lay run u0 in
theorem originFields :
    (Z).desk.shelf.B=s.desk.shelf.B ∧ (Z).desk.shelf.N=s.desk.shelf.N := by
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1,←same]
  exact ⟨rfl,rfl⟩

omit lay run in
theorem realFee (mi : i∈ends (graph u)) :
    col (Z).desk.shelf.rows w.p i=col s.desk.shelf.rows w.p i := by
  have eq := h.originFields (p:=p) (xs:=xs) (q:=q) (pool:=pool) (r:=r) mk same
  have sp := h.newSparse (p:=p) (xs:=xs) (q:=q) (pool:=pool) mk u0
  have p0 := h.armed.ready.live.sparse
  unfold col
  rcases List.mem_append.mp (h.armed.ready.table.part.mem_iff.mp mi) with before|after
  · have left : i∈s.desk.shelf.rows := List.mem_append_left _ before
    have right : i∈(Z).desk.shelf.rows := List.mem_append_left _ (eq.1.symm ▸ before)
    rw [ite_eq_left right,ite_eq_left left]
  have oldN : i∈s.desk.shelf.cols := List.mem_append_left _ after
  have newN : i∈(Z).desk.shelf.cols := List.mem_append_left _ (eq.2.symm ▸ after)
  rw [ite_eq_right (fun e=>Shelf.noCross sp e newN),ite_eq_right (fun e=>Shelf.noCross p0 e oldN)]

theorem visibleFee (mi : i∈(Z).desk.shelf.axes)
    (openAt : (Z).desk.s.candidate i=true ∨ (Z).desk.s.g.role i=.idle) :
    (Z).desk.s.g.h i=height w.sets (w.cs.erase k) w.p w.q i := by
  have child := (u0.activePanel (p:=p) (xs:=xs) (q:=q) (pool:=pool)).mem_iff.mp mi
  have axis : i∈l.desk.shelf.axes := u0.chart.axes.mem_iff.mpr (insidePanel u0.br.toExt child)
  have fee : (Z).desk.s.g.h i=(l.tick δ).desk.s.g.h i :=
    congrFun (Thread.heights (s:=l) (b:=h.board) (m:=mk) (δ:=δ)
      (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)) i
  have price := BoardHeight.extend u0.br child
  rw [fee]
  refine Eq.trans ?_ price
  by_cases center : l.desk.s.g.block i=l.desk.s.g.block D
  · exact (u0.center _ axis center).symm
  obtain ⟨_,role,cand⟩ := u0.original lay run axis center
  rw [role,cand] at openAt
  rw [same]
  rcases openAt with on|off
  · exact h.escrow.ledger.prices i (by rw [←same];exact on)
  exact h.escrow.passive i (by rw [←same];exact axis) (by rw [←same];exact off)

variable [Std.IsLinearOrder P] [OrderedAdd P]
theorem ledgerAgain (good : ParentReady h.board k) (bound : (Z).desk.unrestricted) :
    (Z).desk.Ledger w.sets w.q (w.cs.erase k) w.p [] := by
  have a := (RebuildRetire.retiredValid (s:=h.board) mk u0.valid good.coherent
    good.latch u0.br.zero).1
  refine ⟨a.nonneg,by simp,fun i ci=>h.visibleFee mk same u0 lay run (bound _ ci) (.inl ci),?_⟩
  rw [Thread.matrix (s:=l) (b:=h.board) (m:=mk) (δ:=δ)
    (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)]
  exact a.dual

theorem escrowAgain (good : ParentReady h.board k) (bound : (Z).desk.unrestricted)
    (net : Network u (Z).desk (Tag) (forgetKey w k)) :
    Escrow sc u (Z).desk (Tag) (forgetKey w k) := by
  refine ⟨net,?_,fun i mi=>h.escrow.due i (List.mem_of_mem_erase mi),
    h.ledgerAgain mk same u0 lay run good bound,fun i mi idle=>h.visibleFee mk same u0 lay run mi (.inr idle)⟩
  intro pair m
  obtain ⟨x,y⟩ := bothEnds m
  change col (Z).desk.shelf.rows w.p pair.1 + col (Z).desk.shelf.rows w.p pair.2 = _
  rw [h.realFee (p:=p) (xs:=xs) (q:=q) (pool:=pool) mk same u0 x,
    h.realFee (p:=p) (xs:=xs) (q:=q) (pool:=pool) mk same u0 y]
  exact h.escrow.ff _ m

#print axioms newLayout
#print axioms realFee
#print axioms ledgerAgain
#print axioms escrowAgain
end PortChart.Exit.Station
