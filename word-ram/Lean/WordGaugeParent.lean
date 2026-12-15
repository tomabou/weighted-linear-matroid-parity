import WordGaugeDouble
namespace WordOrbit.Parent
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open PortLedger (Record)
open Reopen WordRelative.Source WordOrbit.Packed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P} {T : TensorBlocks.Table}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}
  {s v : Frontline F P} {w W : Books P} {i j k d t n r : Nat} {c : Cutout}

open BoardCalendar BoardWalk
variable {N p e : Nat} {g h : Book P} {prev : Nat→Nat} {A : Desk F P}
  {pool : Nat→Roster} {q : Tiles} {xs : Legs} {l : Log F P}

def Matches (N : Nat) (g : Book P) (prev : Nat→Nat) :=
  ∀i,g.g.role i=.plus → prev (g.g.block i)=(g.prev (g.g.block i)).getD N

def set (prev : Nat→Nat) (k val : Nat) (j : Nat) := if j=k then val else prev j
def line (N : Nat) (g : Book P) (c : Cutout) :=
  (g.tipKey c,(g.before c).getD N)
def fold (N : Nat) (g : Book P) (c : Cutout) (prev : Nat→Nat) :=
  set prev (line N g c).1 (line N g c).2
def move (d e : Nat) (prev : Nat→Nat) (j : Nat) := Book.reroute d e (prev j)

theorem folded (m : Matches N g prev) : Matches N (g.fold c t d) (fold N g c prev) := by
  intro i s
  change _=(if (g.fold c t d).g.block i=g.tipKey c then g.before c else g.prev _).getD N
  unfold fold line set
  dsimp only
  by_cases eq:(g.fold c t d).g.block i=g.tipKey c
  · rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right eq,ite_eq_right eq]
  have off : ¬(i=t ∨ i=d):=fun h=>eq (ite_eq_left h)
  have away : ¬g.activeKey c (g.g.block i):=by
    intro u
    apply eq
    unfold Book.activeKey at u
    change (if i=t ∨ i=d then g.tipKey c else c.fuse g.g.block i)=_
    rw [ite_eq_right off,Cutout.fuse,ite_eq_left u]
    rfl
  have live : g.g.role i=.plus:=by
    simp only [Book.fold,ite_eq_right off,ite_eq_right away] at s;exact s
  have key : (g.fold c t d).g.block i=g.g.block i:=by
    unfold Book.activeKey at away
    simp only [Book.fold,ite_eq_right off,Cutout.fuse,ite_eq_right away]
  rw [key]
  exact m i live

theorem wake (m : Matches N g prev) (a : Roster) :
    Matches N (g.wake a r i) (set prev (g.g.block i) r) := by
  intro j sj
  change (if g.g.block j=g.g.block i then r else prev (g.g.block j))=
    (if g.g.block j=g.g.block i then some r else g.prev (g.g.block j)).getD N
  split
  · rfl
  next ne=>exact m _ (by simp only [Book.wake,ite_eq_right ne] at sj;exact sj)

theorem redirect (dN : d<N) (o : Option Nat) :
    Book.reroute d e (o.getD N)=(o.map (Book.reroute d e)).getD N := by
  cases o
  · simp [Book.reroute,Nat.ne_of_gt dN]
  rfl

theorem swing (m : Matches N g prev) (sd : g.g.role d=.plus) (dN : d<N) :
    Matches N (g.reorient d) (move d (g.entry d) prev) := by
  intro i si
  obtain ⟨j,s,k⟩:∃j,g.g.role j=.plus ∧ g.g.block i=g.g.block j:=by
    by_cases h:g.g.block i=g.g.block d
    · exact ⟨d,sd,h⟩
    exact ⟨i,by simp only [Book.reorient,ite_eq_right h] at si;exact si,rfl⟩
  change Book.reroute d (g.entry d) (prev (g.g.block i))=
    ((g.prev (g.g.block i)).map (Book.reroute d (g.entry d))).getD N
  rw [k,m _ s,redirect dN]

def script (f : Nat→Nat) : Nat→Legs→Legs
  | _,[]=>[]
  | r,(i,j)::xs=>(f i,r)::script f j xs
def update (p : Nat→Nat) (xs : Legs) :=
  xs.foldl (fun s a=>set s a.1 a.2) p

theorem length (f : Nat→Nat) : (script f r xs).length=xs.length := by
  induction xs generalizing r with
  | nil=>rfl
  | cons a xs ih=>simp [script,ih]

theorem cascade (m : Matches N l.desk.s prev) :
    Matches N (Log.cascade q pool l r xs).desk.s (update prev (script l.desk.s.g.block r xs)) := by
  induction xs generalizing l r prev with
  | nil=>exact m
  | cons z xs ih=>
    rcases z with ⟨i,j⟩
    exact ih (l:=l.wake (pool (q.key i)) r i) (r:=j) (wake m _)

theorem spread {z : RebuildLive.State F (Lex P)} {mk : k∈z.w.keys} {δ : Lex P}
    (m : Matches N l.desk.s prev) (bound : RebuildMove.bud z.w k<N) :
    Matches N (l.spread z k mk δ q p n).desk.s (move (RebuildMove.bud z.w k) p prev) := by
  intro i si
  have active:=si
  rw [Log.splitRole] at active
  split at active
  · contradiction
  next ne=>
    rw [Log.splitKey,ite_eq_right ne]
    unfold move
    rw [m i active,redirect bound]
    rfl

#print axioms folded
#print axioms swing
#print axioms cascade
#print axioms spread
end WordOrbit.Parent
