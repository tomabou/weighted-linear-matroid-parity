import BoardOpenRate
/-! Actual block tags after a split furnish the normalized cap schedule. -/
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
include h mk pay same

omit pay in
theorem outsideIndex (lt : j<l.offset) (away : j≠B) :
    (Z).desk.s.g.block i=j ↔ (A).g.block i=j := by
  rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same]
  split
  next center =>
    exact ⟨fun e=>by omega,fun e=>False.elim (away (e.symm.trans center))⟩
  exact Iff.rfl

include u0
theorem insideIndex (mi : i∈(Z).desk.shelf.axes) :
    (Z).desk.s.g.block i=l.offset+j ↔ w.sets k i=true ∧ q.key i=j := by
  have live := (h.hereAfter mk u0).mp mi
  have lt := below same live.1
  rw [h.slotAfter mk pay u0 mi,h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same]
  split
  next eq =>
    exact ⟨fun e=>⟨eq,Nat.add_left_cancel e⟩,fun e=>congrArg (l.offset+·) e.2⟩
  next ne => exact ⟨fun _=>by omega,fun e=>False.elim (ne e.1)⟩

omit u0 in
theorem splitCover (c : Census h k q.key pool) (mj : j∈w.cs.erase k) :
    ∃ d, (Tag) ((Z).desk.s.g.block (w.link j).1)=some d := by
  obtain ⟨ne,old⟩ := h.escrow.unique.mem_erase_iff.mp mj
  have ax := (h.escrow.axes old).1
  rw [h.addressAfter (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same]
  split
  next center =>
    have nd : (w.link j).1≠D := fun e=>RebuildGateGeometry.notOwn (w:=h.board.w) mk old ne
      (.inl e.symm) (RebuildMove.budSlot h.board.w k)
    have occ := (occupiedAt (key:=q.key) (i:=q.key (w.link j).1)).mpr
      ⟨j,mj,(h.tagAll mk pay ax).mpr ⟨center,nd⟩,rfl⟩
    exact ⟨_,h.readHead mk pay same c occ⟩
  next away =>
    have lt := below same ax
    obtain ⟨d,tag⟩ := h.ports.cover j old
    have diff : (A).g.block (w.link j).1≠l.desk.s.g.block D := by
      have eq : l.desk.s.g.block D=B := by rw [←same];rfl
      exact fun e=>away (e.trans eq)
    exact ⟨d,by rw [remarks,ite_eq_left lt,ite_eq_right diff];exact tag⟩

theorem splitTop (c : Census h k q.key pool) (label : (Tag) j=some d) :
    ∃ z∈w.cs.erase k, (d=(w.link z).1 ∨ d=(w.link z).2) ∧
      ∀ x∈(Z).desk.shelf.axes,w.sets z x=true ↔ (Z).desk.s.g.block x=j ∧ x≠d := by
  rcases h.readName same label with ⟨lt,away,old⟩|⟨y,here,keep,root⟩
  · obtain ⟨z,mz,dummy,area⟩ := h.ports.top _ _ old
    have ne : z≠k := by
      intro eq
      subst z
      apply away
      have h0 := (h.escrow.marks _ _ old).2.1
      have same : (A).g.block d=(A).g.block (w.link k).1 := by
        rcases dummy with left|right
        · exact congrArg (A).g.block left
        exact (congrArg (A).g.block right).trans (h.escrow.inner _ mk).symm
      exact h0.symm.trans (same.trans (h.escrow.stalk mk).2.1.symm)
    refine ⟨z,h.escrow.unique.mem_erase_iff.mpr ⟨ne,mz⟩,dummy,?_⟩
    intro x live
    rw [h.outsideIndex (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same lt away]
    exact area x ((h.hereAfter mk u0).mp live).1
  subst d
  obtain ⟨z,mz,stem,_,_,_,area⟩ := c.head _ keep
  refine ⟨z,mz,?_,?_⟩
  · rw [stem]; exact RebuildMove.budSlot h.board.w z
  intro x live
  obtain ⟨axis,out⟩ := (h.hereAfter mk u0).mp live
  rw [here,h.insideIndex mk pay same u0 live,area x (h.rowOrder.mem_iff.mp axis) out]
  exact and_assoc.symm


include lay run
theorem splitSweep (c : Census h k q.key pool) (f : Faces q h.board.M pool)
    (label : (Tag) j=some d) (mi : i∈(Z).desk.shelf.axes)
    (eq : (Z).desk.s.g.block i=j) (diff : i≠d)
    (vis : (Z).desk.s.candidate i=true ∨ (Z).desk.s.g.role i=.idle) :
    (Z).desk.s.g.role i=reverseRole ((Z).desk.s.g.role d) := by
  rcases h.readName same label with ⟨lt,away,old⟩|⟨y,here,keep,root⟩
  · have prior := (h.outsideIndex (q:=q) (pool:=pool) (xs:=xs) (p:=p) (r:=r) mk same lt away).mp eq
    have x := ((h.hereAfter mk u0).mp mi).1
    obtain ⟨live,owner,_⟩ := h.escrow.marks _ _ old
    have outer := @Ports.sweep F P s.desk s.mark w h.ports j d old i x prior diff
    rw [←same] at x prior live owner away outer
    have left := u0.original lay run (i:=i) x (fun e=>away (prior.symm.trans e))
    have right := u0.original lay run (i:=d) live (fun e=>away (owner.symm.trans e))
    rw [left.2.1,right.2.1]
    rw [left.2.1,left.2.2] at vis
    exact outer vis
  rw [here] at eq
  have on := (h.insideIndex mk pay same u0 mi).mp eq
  have group := (h.slotAfter mk pay u0 mi).mp on.1
  obtain ⟨live,addr,_⟩ := h.splitMarks (xs:=xs) (p:=p) mk pay same u0 c label
  rw [here] at addr
  have yes := (h.insideIndex mk pay same u0 live).mp addr
  have group' := (h.slotAfter mk pay u0 live).mp yes.1
  rw [←same] at group group'
  exact u0.openRate lay run f group group' (by rw [on.2,root]) (yes.2.trans on.2.symm) diff vis

theorem portsAgain (c : Census h k q.key pool) (f : Faces q h.board.M pool) :
    Ports (Z).desk (Tag) (forgetKey w k) :=
  ⟨fun _ m=>h.splitCover mk pay same c m,fun _ _ m=>h.splitTop mk pay same u0 c m,
    fun _ _ m _ n p d v=>h.splitSweep mk pay same u0 lay run c f m n p d v⟩

#print axioms splitCover
#print axioms splitTop
#print axioms portsAgain
end PortChart.Exit.Station
