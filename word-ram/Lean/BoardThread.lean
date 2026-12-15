import BoardSpread
/-!
Thread an actual paid negative block through all the immediate children
visited by the selected route. This file establishes history, exact
directions, paid contacts and resulting address table; in particular
it does *not* postulate a protected post-state.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [IntModule P] {s : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d u : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs}

def baseDepth (s : Log F P) (r : Nat) (xs : Legs) :=
  s.desk.s.depth (s.desk.s.g.block r) * (xs.length + 1)

structure Thread (s : Log F P) (b : RebuildLive.State F (Lex P)) (k g r : Nat)
    (m : k ∈ b.w.keys) (sc : Scalars P) (δ : Lex P)
    (q : Tiles) (pool : Nat → Roster) (e p : Nat) (xs : Legs) : Prop where
  arm : Relay s b k r e p m δ
  choice : SafeChoice b k r g e p m
  route : Route (Driven q pool) (Bridge s b k m δ) e p xs
  unique : (keys q.key xs).Nodup
  bound : xs.length ≤ q.units.length
  history : History sc (s.tick δ) (s.openArm b k m δ q pool r p xs)
  proof : Log.Authorized q pool (s.spread b k m δ q p xs.length) r xs
  placed : (s.openArm b k m δ q pool r p xs).Packed q pool r (baseDepth s r xs) xs

namespace Break
variable (a : Break s b k r g m sc δ)
include a

theorem install (co : Coherent b.w b.cs) (sealOK : Seal b k)
    (layout : Inside q G b k g) (faces : Faces q b.M pool)
    (arm : Relay s b k r e p m δ) (choice : SafeChoice b k r g e p m)
    (rt : Route (Driven q pool) (Bridge s b k m δ) e p xs)
    (nd : (keys q.key xs).Nodup) (len : xs.length ≤ q.units.length) :
    Thread s b k g r m sc δ q pool e p xs := by
  let z := s.spread b k m δ q p xs.length
  have leader := (a.port arm).leader
  have out : s.desk.s.g.block r ≠ s.desk.s.g.block (bud b.w k) := leader.2
  have send : z.desk.s.g.role r = .plus := by
    rw [Log.splitRole,ite_eq_right out]
    exact leader.1
  have level : z.desk.s.depth (z.desk.s.g.block r) = baseDepth s r xs := by
    rw [Log.splitKey,ite_eq_right out]; rfl
  have links : ∀ i j, Bridge s b k m δ i j → z.Contact i j := by
    rintro i j ⟨tie,⟨_,_,h⟩|⟨_,_,h⟩⟩
    · exact ⟨.inl h,tie⟩
    exact ⟨.inr h,tie⟩
  obtain ⟨hist,auth,paid⟩ := Log.traverse sc layout.layout faces.apart
    (a.named layout) a.vacant (a.rest layout rt) links rt nd send ⟨arm.left,arm.tight⟩ level
  exact ⟨arm,choice,rt,nd,len,.thenDo (a.spreadHistory co sealOK) hist,auth,paid⟩

theorem thread [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
    (good : ParentReady b k) (layout : Inside q G b k g) (faces : Faces q b.M pool) :
    let z := orient b k r g (q.mate q.t) m
    Thread s b k g r m sc δ q pool z.1 z.2 (itinerary q b k g r m) := by
  obtain ⟨arm,pick,rt,nd,size⟩ := a.ordered good.guards layout faces
  exact a.install good.coherent good.latch
    layout faces arm pick rt nd size

#print axioms install
#print axioms thread
end Break

namespace Thread
variable (h : Thread s b k g r m sc δ q pool e p xs)
include h

theorem emitter :
    let z := s.openArm b k m δ q pool r p xs
    z.desk.s.g.role p = .plus ∧ z.desk.s.depth (z.desk.s.g.block p) = baseDepth s r xs + xs.length :=
  Break.packedExit h.route h.placed

omit h [LE P] in
theorem table :
    let z := s.openArm b k m δ q pool r p xs
    let u := s.spread b k m δ q p xs.length
    z.desk.shelf = u.desk.shelf ∧ z.desk.s.g.block = u.desk.s.g.block ∧
    z.desk.s.g.h = u.desk.s.g.h ∧ z.desk.s.owner = u.desk.s.owner := Log.chart

theorem exterior (a : Break s b k r g m sc δ) (lay : Inside q G b k g)
    (mi : i ∈ s.desk.shelf.axes) (ne : s.desk.s.g.block i ≠ s.desk.s.g.block (bud b.w k)) :
    let z := s.openArm b k m δ q pool r p xs
    z.desk.s.g.block i = s.desk.s.g.block i ∧ z.desk.s.g.role i = s.desk.s.g.role i ∧
    z.desk.s.candidate i = s.desk.s.candidate i ∧
    z.desk.s.gate (s.desk.s.g.block i) = s.desk.s.gate (s.desk.s.g.block i) ∧
    z.desk.s.prev (s.desk.s.g.block i) = (s.desk.s.prev (s.desk.s.g.block i)).map
      (Book.reroute (bud b.w k) p) ∧
    z.desk.s.depth (s.desk.s.g.block i) = s.desk.s.depth (s.desk.s.g.block i) * (xs.length+1) := by
  let z := s.openArm b k m δ q pool r p xs
  let u := s.spread b k m δ q p xs.length
  have addr : u.desk.s.g.block i = s.desk.s.g.block i := by rw [Log.splitKey,ite_eq_right ne]
  have f : u.Fixed z i := Log.fixed ((a.named lay).ofRoute lay.layout h.route)
    (fun k _ eq => Log.smallerBlock _ mi (addr.symm.trans eq))
  have ret := f.block.trans addr
  have role : u.desk.s.g.role i = s.desk.s.g.role i := by rw [Log.splitRole,ite_eq_right ne]
  have label : u.desk.s.candidate i = s.desk.s.candidate i := ite_eq_right ne
  obtain ⟨_,hr,hc,prev,gate,depth⟩ := f
  rw [ret,addr] at prev gate depth
  exact ⟨ret,hr.trans role,hc.trans label,gate,prev,depth⟩

#print axioms emitter
#print axioms table
#print axioms exterior
end Thread
end BoardCalendar
