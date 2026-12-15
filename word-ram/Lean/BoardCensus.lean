import BoardSplitMap
/-!
Static geometric incidence of the old constituent labels. A child
is marked precisely when at least one surviving dummy pair belongs
to it. Only the cut keys, panel geometry, and stored stems are read.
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


def occupied (w : Books P) (k : Nat) (key : Nat→Nat) (index : Nat) :=
  (w.cs.erase k).any (fun j => w.sets k (w.link j).1 && decide (key (w.link j).1=index))

omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] in
theorem occupiedAt : occupied w k key i = true ↔
    ∃ j∈w.cs.erase k, w.sets k (w.link j).1 = true ∧ key (w.link j).1=i := by
  simp only [occupied,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

structure Census (h : Station sc u s w) (k : Nat) (key : Nat→Nat) (pool : Nat→Roster) : Prop where
  line : ∀ a∈graph u,w.sets k a.1=true → key a.1=key a.2
  pair : ∀ j∈w.cs.erase k,w.sets k (w.link j).1=true → key (w.link j).1=key (w.link j).2
  head : ∀ i,occupied w k key i=true → ∃ j∈w.cs.erase k,
    (pool i).stem=w.stalk j ∧ w.sets k (pool i).stem=true ∧ key (pool i).stem=i ∧
    (∀ r∈w.cs.erase k,w.sets r (pool i).stem=false) ∧
    ∀ x∈h.board.w.panel, ¬RebuildGeometry.slot h.board.w k x →
      (w.sets j x=true ↔ w.sets k x=true ∧ key x=i ∧ x≠(pool i).stem)

local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
include h mk pay u0 same
theorem splitLocal (hold : Substantial s.desk s.mark w) (co : Cohort h k q.key) :
    Local (Z).desk w.sets (w.cs.erase k) := by
  refine ⟨fun _ m _ yes=>h.scopeAfter mk pay u0 m yes,?_⟩
  intro j mj x y a b
  obtain ⟨ne,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  have eq := h.escrow.loc.block _ old _ _ a b
  rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
    h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,eq]
  split
  next inside =>
    have expect := (h.escrow.atKey old b).trans inside
    have money := h.childPaid mk pay hold mj expect
    have ax := h.scopeAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay u0 mj a
    have ay := h.scopeAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) mk pay u0 mj b
    exact congrArg (l.offset+·) (co j old ne money x
      (h.rowOrder.mem_iff.mp (h.escrow.loc.scope _ old _ a)) y
      (h.rowOrder.mem_iff.mp (h.escrow.loc.scope _ old _ b))
      ((h.slotAfter mk pay u0 ax).mpr (eq.trans inside))
      ((h.slotAfter mk pay u0 ay).mpr inside) a b)
  rfl

omit u0 in
theorem splitWhole (c : Census h k q.key pool) (x : Nat×Nat) (m : x∈graph u) :
    (Z).desk.s.g.block x.1=(Z).desk.s.g.block x.2 := by
  have eq := h.escrow.whole x m
  rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
    h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,eq]
  split
  next here =>
    have valid : x.1 ∈ (retired h.board k mk).w.panel :=
      List.mem_append_left _ (bothEnds m).1
    have no := oldAway (RebuildRetire.ext mk) valid
    have off : x.1≠D := fun e=>(show RebuildGeometry.slot h.board.w k x.1
      from e.symm ▸ RebuildMove.budSlot _ _).elim no.1 no.2
    have axis := (h.escrow.realAxes h.armed.ready.table m).1
    exact congrArg (l.offset+·) (c.line _ m ((h.tagAll mk pay axis).mpr ⟨eq.trans here,off⟩))
  rfl

omit u0 in
theorem splitInner (c : Census h k q.key pool) (m : j∈w.cs.erase k) :
    (Z).desk.s.g.block (w.link j).1=(Z).desk.s.g.block (w.link j).2 := by
  obtain ⟨ne,old⟩ := h.escrow.unique.mem_erase_iff.mp m
  have eq := h.escrow.inner j old
  rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,
    h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same,eq]
  split
  next here =>
    have off : (w.link j).1≠D := fun e=>RebuildGateGeometry.notOwn (w:=h.board.w) mk old ne
      (.inl e.symm) (RebuildMove.budSlot h.board.w k)
    have axis := (h.escrow.axes old).1
    exact congrArg (l.offset+·) (c.pair _ m ((h.tagAll mk pay axis).mpr ⟨eq.trans here,off⟩))
  rfl

#print axioms splitLocal
#print axioms splitWhole
#print axioms splitInner
end PortChart.Exit.Station
