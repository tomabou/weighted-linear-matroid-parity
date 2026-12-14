import BoardShadePorts
/-!
Room for a dormant constituent after a negative retirement.
Its labels are those of the old child certificate, not a new search oracle.
-/
namespace ForestLine.Executable.Desk
open Lean.Grind ParityPrice ParityCode ForestChain
variable {F P : Type} [IntModule P] [LE P]
  {a b : Desk F P} {k : Nat} {p : Roster} {sc : Scalars P}

theorem Resting.renewed (h : a.Resting sc p k)
    (ls : b.s.ls=a.s.ls) (sign : b.s.sign=a.s.sign)
    (sub : ∀ i, a.s.Own k i → b.s.Own k i)
    (live : ∀ i, p.site i → i∈b.shelf.axes ∧ b.s.g.block i=k)
    (price : ∀ i, p.site i → b.s.g.h i=a.s.g.h i) :
    b.Resting sc p k := by
  obtain ⟨n,L,N,Q⟩ := h.node
  refine ⟨h.apart,h.active,live,?_⟩
  rw [ls,sign]
  exact ⟨n.region sub,L,n.regionNormal sub N,
    n.regionPrice sub Q (fun i hi=>price i (.inr ((L _).mp hi)))
      (congrArg Neg.neg (price _ (.inl rfl)))⟩

end ForestLine.Executable.Desk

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

omit pay same lay run in
theorem reentry (v : Child l h.board k q sc (pool j) j) :
    (Z).desk.Resting sc (pool j) (l.offset+j) := by
  have old := u0.child (p:=p) (width:=xs.length) v
  rw [Log.tintSpread (b:=h.board) (m:=mk)] at old
  have sign := Log.signs (s:=l.spread h.board k mk δ q p xs.length) (r:=r)
    (xs:=xs) (pool:=pool) (q:=q)
  have tab := Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)
  refine old.renewed sign.2.1 sign.2.2 ?_ ?_ ?_
  · intro t yes
    unfold Book.Own
    rw [tab.2.2.2]
    exact yes
  · intro t site
    rw [tab.1,tab.2.1]
    exact old.live t site
  intro i site
  obtain ⟨mi,inside,_⟩ := v.site _ site
  rw [Thread.heights (b:=h.board) (m:=mk)]
  exact (u0.center _ (u0.chart.axes.mem_iff.mpr mi) (u0.neg.block _ mi inside)).symm

omit pay lay run u0 in
theorem keepOwner (away : j≠B) (y : Nat) (own : (A).Own j y) :
    (Z).desk.s.Own j y := by
  rw [←same] at own away
  unfold Book.Own at *
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).2.2.2]
  change l.desk.s.owner y=j at own
  change j≠l.desk.s.g.block D at away
  change (if l.desk.s.owner y = l.desk.s.g.block D then l.offset+q.key (2*y)
      else l.desk.s.owner y)=j
  rw [ite_eq_right (fun e=>away (own.symm.trans e)),own]

omit pay in
theorem outerRest {a : Roster} (away : j≠B) (old : s.desk.Resting sc a j) :
    (Z).desk.Resting sc a j := by
  have sign := h.stableSigns (p:=p) (r:=r) (pool:=pool) (q:=q) (xs:=xs) mk same
  refine old.renewed sign.2.1 sign.2.2 (h.keepOwner mk same away) ?_ ?_
  · intro i site
    obtain ⟨mi,addr⟩ := old.live i site
    obtain ⟨new,idx,_⟩ := h.preserved mk same u0 lay run mi (fun e=>away (addr.symm.trans e))
    exact ⟨new,idx.trans addr⟩
  intro i _
  rw [Thread.heights (b:=h.board) (m:=mk),←same]
  rfl

#print axioms reentry
#print axioms outerRest
end PortChart.Exit.Station
