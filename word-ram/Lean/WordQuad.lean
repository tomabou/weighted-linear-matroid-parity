import WordRelativeClock
import WordOrbit
import PortChartRoundEvent
namespace WordRelative
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open RebuildMove (bud tip)
open ForestLine.Executable.Desk (Response)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s z : Frontline F P} {w : Books P}
  {l a : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout} {memo : Diary}
  {q : Tiles} {b : RebuildLive.State F (Lex P)} {m : k∈b.w.keys}
open Station (splitKey splitPool father dictionary remarks occupied forgetKey)
open BoardCalendar (orient itinerary)

open ParityPriceRead ParityRoute
open PortController (grand)
variable {storage : Nat→Nat→List Nat} {old : RoundState sc u s w routes storage}
  {ls : List Nat} {f g : Nat→Int} {X Y : Lex P}


/-- A vector lift exists for the complete fourfold auxiliary value.
No canonical digit or digit bound is imposed by this predicate. -/
def Quad (sc : Scalars P) (ls : List Nat) (x : Lex P) :=
  ∃ f, Tagged sc ls x f

theorem Quad.zero (sc : Scalars P) (ls : List Nat) : Quad sc ls 0 := by
  refine ⟨fun _ => 0,?_⟩
  rw [Tagged,ParityChain.code_zero _ _ (fun _ _ => rfl),Enc,IntModule.zero_zsmul]
  change ((0:P)+0)+(0+0)=0
  grind

theorem Quad.neg (a : Quad sc ls X) : Quad sc ls (-X) := by
  obtain ⟨f,h⟩ := a
  have z := negative h
  rw [show -(X+X)= -X + -X by grind] at z
  exact ⟨_,z⟩

theorem Quad.add (a : Quad sc ls X) (b : Quad sc ls Y) : Quad sc ls (X+Y) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,m⟩ := b
  have z := joined h m
  rw [show X+X+(Y+Y)= (X+Y)+(X+Y) by grind] at z
  exact ⟨_,z⟩

theorem Quad.sub (a : Quad sc ls X) (b : Quad sc ls Y) : Quad sc ls (X-Y) := by
  rw [show X-Y=X + -Y by grind];exact a.add b.neg

theorem Quad.drift (a : Quad sc ls X) (b : Quad sc ls Y) (r : Role) :
    Quad sc ls (ParityGuard.move r X Y) := by
  cases r
  · first | exact a | exact a.add b | exact a.sub b
  · first | exact a | exact a.add b | exact a.sub b
  · first | exact a | exact a.add b | exact a.sub b

theorem Quad.velocity (a : Quad sc ls δ) (s : Frontline F P) (i : Nat) :
    Quad sc ls (PortChart.Exit.velocity s.desk s.mark δ i) := by
  unfold PortChart.Exit.velocity
  split
  · exact (Quad.zero _ _).drift a _
  split
  · exact (Quad.zero _ _).drift a _
  exact Quad.zero _ _

structure Table (sc : Scalars P) (ls : List Nat) (w : Books P) : Prop where
  raw : ∀ i, Quad sc ls (w.p i)
  fee : ∀ k, Quad sc ls (w.q k)

theorem Table.depth (h : Table sc ls w) (L : List Nat) (i : Nat) :
    Quad sc ls (ParityShieldPort.depth w.sets w.q L i) := by
  induction L with
  | nil => exact Quad.zero _ _
  | cons k L ih =>
    rw [ParityShieldPort.depth]
    refine Quad.add ?_ ih
    split
    · exact h.fee k
    exact Quad.zero _ _

theorem Table.price (h : Table sc ls w) (i : Nat) :
    Quad sc ls (ParityProgressWitness.height w.sets w.cs w.p w.q i) :=
  (h.raw i).sub (h.depth _ _)

theorem Table.tick (h : Table sc ls w) (d : Quad sc ls δ) (s : Frontline F P) :
    Table sc ls (w.tick s.desk s.mark δ) :=
  ⟨fun i => (h.raw i).add (d.velocity s i),
   fun k => (h.fee k).add ((d.velocity s _).add (d.velocity s _))⟩

theorem Table.forget (h : Table sc ls w) (k : Nat) :
    Table sc ls (forgetKey w k) := ⟨h.raw,h.fee⟩

structure Lattice (sc : Scalars P) (ls : List Nat) (s : Frontline F P) (w : Books P)
    : Prop extends Table sc ls w where
  origin : Quad sc ls s.desk.s.origin
  stored : ∀ i, Quad sc ls (s.desk.s.g.h i)

theorem Lattice.clock (h : Lattice sc ls s w) (d : Quad sc ls δ) :
    Lattice sc ls (s.shift δ) (w.tick s.desk s.mark δ) :=
  ⟨h.toTable.tick d s,h.origin.sub d,fun i => (h.stored i).drift d _⟩

theorem Lattice.request (pre : Lattice sc (List.range (grand u)) s w)
    (evt : old.Trigger δ) : Quad sc (List.range (grand u)) δ := by
  rcases evt.first.1 with hit|⟨i,j,ok,time,_⟩
  · obtain ⟨k,_,m,pay,eq⟩ := Books.capRead hit
    rw [show δ=w.q k by grind]
    exact pre.fee k
  unfold deadline at time
  dsimp only at time
  split at time
  next both =>
    obtain ⟨a,b⟩ := crossing old.mounted.st.armed.ready.live.book ⟨i,both.1⟩ ⟨j,both.2⟩ time
    rw [old.folios.correspon.labels] at a
    rw [show δ=s.desk.s.origin-(s.desk.s.origin-δ) by grind]
    exact pre.origin.sub ⟨_,a⟩
  rw [show δ=s.desk.s.g.h i+s.desk.s.g.h j by grind]
  exact (pre.stored i).add (pre.stored j)


theorem Lattice.fold (pre : Lattice sc ls s w) (c : Cutout) (t d : Nat) :
    Lattice sc ls ⟨s.desk.clip c t d,Response.fuse.next s.desk c d s.mark,s.pool⟩
       (w.folder s.desk c t d) := by
  have raw (i : Nat) : Quad sc ls (PortChart.Exit.install w.p s.desk.s.g.h (s.desk.tag c t d) i) := by
    unfold PortChart.Exit.install
    split
    · exact (pre.stored _).neg
    split
    · exact pre.stored _
    exact pre.raw i
  refine ⟨?_,pre.origin,?_⟩
  · unfold Books.folder
    dsimp only
    split
    · exact ⟨raw,pre.fee⟩
    refine ⟨raw,?_⟩
    intro i
    simp only [Books.attach,PortChart.Exit.credit]
    split
    · exact Quad.zero _ _
    exact pre.fee _
  intro i
  change Quad sc ls ((s.desk.s.fold c t d).g.h i)
  simp only [Book.fold]
  split
  · exact (pre.stored _).neg
  split <;> exact pre.stored _

theorem Lattice.respond (pre : Lattice sc ls s w) (c : Cutout) (t d : Nat) (ev : Response) :
    Lattice sc ls ⟨ev.apply s.desk c t d,ev.next s.desk c d s.mark,s.pool⟩
       (w.respond s.desk c t d ev) := by
  cases ev with
  | fuse => exact pre.fold c t d
  | swing | scrub => exact ⟨pre.toTable,pre.origin,pre.stored⟩

theorem Lattice.next (pre : Lattice sc ls s w) (step : s.next=some z) :
    Lattice sc ls z (w.next s) := by
  unfold Frontline.next at step
  unfold Books.next
  cases m : s.desk.meet with
  | none =>
    rw [m] at step
    cases e : s.desk.discover with
    | none => simp [e] at step
    | some ij =>
      obtain ⟨i,j⟩ := ij
      simp only [e,Option.some.injEq] at step
      subst z
      exact ⟨pre.toTable,pre.origin,pre.stored⟩
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [m] at step
    by_cases eq : s.desk.ancestorAt i=s.desk.ancestorAt j
    · simp only [ite_eq_left eq,Option.some.injEq] at step
      subst z
      exact pre.respond (s.desk.indexedFork i j) s.desk.vacant (s.desk.vacant+1)
        (s.desk.route s.mark (s.desk.indexedFork i j))
    simp [eq] at step

theorem Lattice.sweep (pre : Lattice sc ls s w) {L : List Nat} (trail : Sweeper.Pass sc u w s L z) :
    Lattice sc ls z w := by
  refine ⟨pre.toTable,?_,?_⟩
  · rw [trail.structural.1];exact pre.origin
  rw [trail.structural.1];exact pre.stored

#print axioms Lattice.request
#print axioms Lattice.clock
#print axioms Lattice.next
#print axioms Lattice.sweep
end WordRelative
