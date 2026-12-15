import ForestRichBinding
import ForestProposal

/-!
# Local port tables to a physical, cross-root walk

No source or previous contraction shape is built in. For a forward
occupied unit I is its entrance, J is the chosen interior trail. For
a reversed one the roles are interchanged; every exposed receiver
uses its own node price. The collision and arms come from Desk.meet
and Desk.trackAt, not a second test on an abstract panel.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGuard ParityUnits
  ParitySenderTrack ParitySenderPair ParitySenderReal ParitySenderCuts
  ParityBR ParityBare ParityDefect ParityLayout
variable {F P : Type}

/-- What the walk reads. The two lists for a non-root are disjoint;
the root has no incoming list. -/
structure Diary where
  I : Nat → List Nat
  J : Nat → List Nat

namespace Diary
variable (d : Diary) (a : Desk F P)

def armAt (v : Nat) :=
  let p := a.trackAt v
  d.J p.1 ++ p.2.flatMap (fun y => d.I y ++ d.J y)

def walk (x y : Nat) := d.armAt a x ++ d.armAt a y

structure Ports (G : Graph Nat) : Prop where
  out : ∀ v, a.s.g.role v = .plus →
    v ∈ d.J v ∧ Port G (d.J v) (d.J v) v ∧
    ∀ i ∈ d.J v, a.s.g.block i = a.s.g.block v ∧
      (a.s.candidate i = true → a.s.g.role i = .plus)
  enter : ∀ v r, a.s.g.role v = .plus → a.s.prev (a.s.g.block v) = some r →
    a.s.entry v ∈ d.I v ∧ Port G (d.I v ++ d.J v) (d.I v) (a.s.entry v) ∧
    OneCut G (d.I v ++ d.J v) (d.I v) ∧
    ∀ i ∈ d.I v, a.s.g.block i = a.s.g.block v ∧ i ∉ d.J v ∧ a.s.g.role i ≠ .plus

structure Traces (G : Graph Nat) (input : Pairs Nat) : Prop where
  entryOdd : ∀ S, G.pos (fun i => S i = true) → ∀ v r, a.s.g.role v = .plus →
    a.s.prev (a.s.g.block v) = some r → Odd S (d.I v)
  exitOdd : ∀ S, G.pos (fun i => S i = true) → ∀ v, a.s.g.role v = .plus → Odd S (d.J v)
  rootLine : ∀ v, a.s.g.role v = .plus → a.s.prev (a.s.g.block v) = none →
    ∃ e ∈ input, ParityDefect.single a.shelf.B e = true ∧
      ∀ f ∈ input, ParityDefect.single (d.J v) f = true ↔ f = e
  full : ∀ v r, a.s.g.role v = .plus → a.s.prev (a.s.g.block v) = some r →
    ∀ e ∈ input, e.1 ∈ d.I v ++ d.J v ↔ e.2 ∈ d.I v ++ d.J v

end Diary

namespace Desk
variable [Field F] [IntModule P] [LE P] {sc : Scalars P}
  {a : Desk F P} {G : Graph Nat} {d : Diary} {i j x y r : Nat}

structure Window (a : Desk F P) (G : Graph Nat) : Prop where
  confined : ∀ c, G.pos c → ∀ i j, c i → c j → a.s.g.block i = a.s.g.block j
  rev : ∀ i j, G.edge i j → G.edge j i
  live : ∀ i j, G.edge i j → i ∈ a.shelf.axes
  exposed : ∀ i j, Outside a.s.g i j → G.edge i j →
    a.s.candidate i = true ∨ a.s.g.role i = .idle
  tight : ∀ i j, Outside a.s.g i j → a.s.candidate i = true →
    a.s.candidate j = true →
    (G.edge i j ↔ Touch a.shelf.M i j ∧ a.s.g.h i + a.s.g.h j = 0)

namespace LiveState
variable (v : a.LiveState sc) (w : a.Window G) (p : d.Ports a G)

include v w
theorem bookExterior (m : a.s.g.role x = .plus)
    (eq : a.s.g.block i = a.s.g.block x) (out : Outside a.s.g i j)
    (hit : G.edge i j) : a.s.candidate i = true :=
  (w.exposed _ _ out hit).resolve_right (fun idle =>
    v.idle i (w.live _ _ hit) idle x m eq.symm)

theorem collisionEdge (m : a.s.g.role i = .plus) (n : a.s.g.role j = .plus)
    (out : Outside a.s.g i j) :
    G.edge i j ↔ Touch a.shelf.M i j ∧ a.s.g.h i + a.s.g.h j = 0 :=
  w.tight _ _ out (v.book.candidate m) (v.book.candidate n)

theorem gateEdge (m : a.s.g.role x = .plus) (e : a.s.prev (a.s.g.block x) = some r) :
    G.edge r (a.s.entry x) := by
  obtain ⟨sr,lt,_,pay⟩ := v.book.parent _ _ m e
  obtain ⟨gate,eq⟩ := v.book.entrance m e
  have off : Outside a.s.g r (a.s.entry x) := by
    intro same
    unfold Book.entry at same
    rw [same,eq] at lt
    exact Nat.lt_irrefl _ lt
  exact (w.tight _ _ off (v.book.candidate sr) gate).mpr ⟨v.links _ _ m e,pay⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

noncomputable def bookAtlas (v : a.LiveState sc) (w : a.Window G) (p : d.Ports a G) :
    Atlas (v.book.allUnits v.unused) G where
  J := d.J
  I := d.I
  gate := a.s.entry
  rev := w.rev
  shift := a.s.shift sc
  tight := fun _ _ h e => v.book.tight h.2.1 h.2.2
    ((v.collisionEdge w h.2.1 h.2.2 h.1).mp e).2
  output := by
    intro v₀ m
    obtain ⟨mem,_,facts⟩ := p.out v₀ m
    refine ⟨mem,?_⟩
    intro i hi
    have b := facts i hi
    exact ⟨b.1,fun _ o e => b.2 (v.bookExterior w m b.1 o e)⟩
  input := by
    intro v₀ r m prior
    obtain ⟨mem,_,_,facts⟩ := p.enter v₀ r m prior
    refine ⟨mem,v.gateEdge w m prior,?_⟩
    intro j hj
    obtain ⟨bj,miss,off⟩ := facts j hj
    refine ⟨bj,miss,?_⟩
    intro i si out hit t ht
    have atJ := v.bookExterior w m bj (Ne.symm out) (w.rev _ _ hit)
    have eq := ((w.tight _ _ out (v.book.candidate si) atJ).mp hit).2
    exact (v.book.recorded v.unused ht).2 j i ⟨atJ,bj⟩ off si eq
  listed := by
    intro x r _ prior t ht
    exact (v.book.enterAt v.unused ht (by change a.s.prev _ = some r at prior; simp [prior])).symm

omit w in
theorem sameTrack (i : Nat) :
    track (v.book.allUnits v.unused) i = track v.family i := by
  suffices ∀ n i xs, climb (v.book.allUnits v.unused) n i xs = climb v.family n i xs
    from this _ i []
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j xs
    rw [climb,climb]
    rw [show (v.book.allUnits v.unused).prev = a.s.prev from rfl,show v.family.prev = a.s.prev from rfl]
    cases a.s.prev (a.s.g.block j) with
    | none => rfl
    | some t => exact ih _ _

include p

theorem locality : ParitySenderPair.Local (v.bookAtlas w p) :=
  ⟨w.confined,fun _ m => (p.out _ m).2.1,fun _ _ m e =>
    ⟨(p.enter _ _ m e).2.1,(p.enter _ _ m e).2.2.1⟩⟩

theorem pathWalk (m : a.s.g.role x = .plus) (n : a.s.g.role y = .plus) :
    path (v.bookAtlas w p) x y = d.walk a x y := by
  unfold Diary.walk Diary.armAt
  rw [v.trackRead m,v.trackRead n,←v.sameTrack x,←v.sameTrack y]
  rfl

theorem markedAtlas {ls : Pairs Nat} (q : d.Traces a G ls) : Marks (v.bookAtlas w p) :=
  ⟨q.exitOdd,q.entryOdd⟩

theorem realAtlas {ls : Pairs Nat} (q : d.Traces a G ls)
    (nd : ls.Nodup) (own : ∀ e ∈ ls, a.s.g.block e.1 = a.s.g.block e.2) :
    Real (v.bookAtlas w p) a.shelf.B ls :=
  ⟨nd,own,q.rootLine,q.full⟩

variable [DecidableEq F] [DecidableEq P]
  (h : a.meet = some (x,y)) (sep : a.ancestorAt x ≠ a.ancestorAt y)
include h sep

omit p in
theorem resolvedPair :
    a.s.g.role x = .plus ∧ a.s.g.role y = .plus ∧
      root (v.book.allUnits v.unused) x ≠ root (v.book.allUnits v.unused) y ∧ G.edge x y := by
  obtain ⟨⟨o,m,n⟩,eq,t⟩ := v.found h
  refine ⟨m,n,?_,(v.collisionEdge w m n o).mpr ⟨t,eq⟩⟩
  rw [root,root,v.sameTrack,v.sameTrack]
  exact v.splitRead h sep

theorem pathUnique : (d.walk a x y).Nodup ∧
    ParityBR.Unique G (fun i => i ∈ d.walk a x y) := by
  obtain ⟨m,n,ne,e⟩ := v.resolvedPair w h sep
  rw [←v.pathWalk w p m n]
  exact ap3 m n ne e (v.locality w p)

theorem onShelf : d.walk a x y ⊆ a.shelf.axes := by
  obtain ⟨m,hit,_⟩ := (v.pathUnique w p h sep).2
  exact fun i hi => w.live _ _ (hit.edge i hi)

theorem partsAt :
    let L := d.walk a x y
    L.Perm ((take a.shelf.B L ++ take a.shelf.D L) ++
      (take a.shelf.N L ++ take a.shelf.E L)) := by
  have q := ParityBare.parts (B:=a.shelf.rows) (N:=a.shelf.cols)
    (v.onShelf w p h sep) v.sparse.1 (v.pathUnique w p h sep).1
  simpa only [Shelf.rows,Shelf.cols,take,List.filter_append] using q

theorem selected {ls : Pairs Nat} (q : d.Traces a G ls)
    (nd : ls.Nodup) (own : ∀ e ∈ ls, a.s.g.block e.1 = a.s.g.block e.2) :
    let L := d.walk a x y
    ParitySenderClose.Hit (v.bookAtlas w p) x y a.shelf.B ls
      (take a.shelf.B L) (take a.shelf.D L) (take a.shelf.N L) (take a.shelf.E L) := by
  obtain ⟨m,n,ne,e⟩ := v.resolvedPair w h sep
  refine ⟨m,n,ne,e,v.locality w p,v.markedAtlas w p q,v.realAtlas w p q nd own,?_⟩
  rw [v.pathWalk w p m n]
  exact v.partsAt w p h sep

#print axioms bookExterior
#print axioms collisionEdge
#print axioms gateEdge
#print axioms sameTrack
#print axioms locality
#print axioms pathWalk
#print axioms markedAtlas
#print axioms realAtlas
#print axioms resolvedPair
#print axioms pathUnique
#print axioms onShelf
#print axioms partsAt
#print axioms selected
end LiveState
end Desk
end ForestLine.Executable
