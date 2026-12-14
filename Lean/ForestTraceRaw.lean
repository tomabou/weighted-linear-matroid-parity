import ForestDictionary
import ForestUnits

/-!
Executable root, arm and path from the arrays of a reached pulse.
The readout uses s.R.length + 1, not a proof-only ranking. A path
with that fuel always reaches its parentless sender: all its
distinct senders are in the live array.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityUnits ParitySenderTrack ParitySenderPair
variable {F P : Type} {u : Input F P} {s : Pulse P} {c : Choice}
  {t : ParityInit.Table Nat F} {x y i j : Nat}
  {xs ys : List Nat}

namespace Choice
variable [IntModule P] [DecidableEq P]
  (c : Choice) (u : Input F P) (t : ParityInit.Table Nat F) (s : Pulse P)

def follow : Nat → Nat → List Nat → Nat × List Nat
  | 0,x,a => (x,a)
  | n+1,x,a =>
    match c.prev u t s (c.blockAt u x) with
    | none => (x,a)
    | some y => follow n y (x::a)

def traceAt (x : Nat) := c.follow u t s (s.R.length+1) x []
def rootAt (x : Nat) := c.blockAt u (c.traceAt u t s x).1
def expand (r : Nat) (xs : List Nat) :=
  c.outlet u r ++ xs.flatMap (fun y => c.receiver u y :: c.outlet u y)
def armAt (x : Nat) :=
  let a := c.traceAt u t s x
  c.expand u a.1 a.2
def routeAt (x y : Nat) := c.armAt u t s x ++ c.armAt u t s y
end Choice

variable {U : Units (c.chart u t s) Nat}

theorem distinctPath (p : Way U i xs x) :
    (i::xs).Nodup ∧ (i::xs) ⊆ s.R ∧ xs.length + U.depth (c.blockAt u i) ≤ U.depth (c.blockAt u x)
      ∧ ∀ k ∈ xs, U.depth (c.blockAt u i) < U.depth (c.blockAt u k) := by
  induction p with
  | last a =>
    exact ⟨by simp,by simpa using sender.mp a,by simp,by simp⟩
  | @next a b bs x sb e _ ih =>
    obtain ⟨sa,d⟩ := U.parent b a sb e
    change U.depth (c.blockAt u a) < U.depth (c.blockAt u b) at d
    have deeper : ∀ k ∈ b::bs, U.depth (c.blockAt u a) < U.depth (c.blockAt u k) := by
      rintro k h
      rcases List.mem_cons.mp h with rfl|m
      · exact d
      exact Nat.lt_trans d (ih.2.2.2 k m)
    refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (deeper _ h),ih.1⟩,?_,?_,deeper⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact sender.mp sa
      exact ih.2.1 a
    rw [List.length_cons]
    have := ih.2.2.1
    omega

theorem followPath (p : Way U i xs x) (prev : U.prev (c.blockAt u i) = none)
    (n : Nat) (a : List Nat) (bound : xs.length < n) :
    climb U n x a = (i,xs ++ a) := by
  suffices H : ∀ r as, Way U r as x → ∀ f : Nat, as.length ≤ f →
      climb U f x a = climb U (f-as.length) r (as++a) by
    rw [H _ _ p n (Nat.le_of_lt bound),
      show n-xs.length = (n-xs.length-1)+1 by omega,climb]
    change U.prev ((c.chart u t s).block i) = none at prev
    rw [prev]
  clear p
  intro r as w
  induction w with
  | last =>
    intro f _
    simp
  | @next r j ys x _ link _ ih =>
    intro f le
    rw [List.length_cons] at le
    rw [ih f (by omega),show f-ys.length=(f-ys.length-1)+1 by omega,
      climb,link,List.length_cons,List.cons_append,Nat.sub_sub]

variable [IntModule P] [DecidableEq P]
  (U : Units (c.chart u t s) Nat) (prev : U.prev = c.prev u t s)

include prev in
theorem readUp (n : Nat) (x : Nat) (a : List Nat) :
    c.follow u t s n x a = climb U n x a := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    rw [Choice.follow,climb,prev]
    rw [show (c.chart u t s).block x = c.blockAt u x from rfl]
    cases c.prev u t s (c.blockAt u x) with
    | none => rfl
    | some j => exact ih _ _

include prev in
theorem trackExact (hx : x ∈ s.R) : track U x = c.traceAt u t s x := by
  obtain ⟨root,p⟩ := generated U (sender.mpr hx)
  obtain ⟨nd,sub,_,_⟩ := distinctPath p
  have len := ParityDefect.subset_bound nd sub
  rw [List.length_cons] at len
  rw [Choice.traceAt,readUp U prev,followPath p root _ _ (by omega),List.append_nil]

include prev in
theorem rootExact (hx : x ∈ s.R) : root U x = c.rootAt u t s x := by
  rw [root,trackExact U prev hx]; rfl

include prev in
theorem traceValid (hx : x ∈ s.R) :
    let a := c.traceAt u t s x
    c.prev u t s (c.blockAt u a.1) = none ∧ Way U a.1 a.2 x ∧
    (a.1::a.2).Nodup ∧ (a.1::a.2) ⊆ s.R := by
  rw [←trackExact U prev hx]
  obtain ⟨p,w⟩ := generated U (sender.mpr hx)
  rw [prev] at p
  exact ⟨p,w,(distinctPath w).1,(distinctPath w).2.1⟩

variable {G : ParityBR.Graph Nat} (A : Atlas U G)
  (entry : ∀ i, A.I i = [c.receiver u i])
  (leave : ∀ i, A.J i = c.outlet u i)

include entry leave in
omit [IntModule P] [DecidableEq P] in
theorem expansion (i : Nat) (xs : List Nat) :
    arm A i xs = c.expand u i xs := by
  simp only [arm,tail,entry,leave,Choice.expand,List.singleton_append]

include prev entry leave in
theorem armExact (hx : x ∈ s.R) :
    ParitySenderTrack.run A x = c.armAt u t s x := by
  rw [ParitySenderTrack.run,trackExact U prev hx,expansion U A entry leave]; rfl

include prev entry leave in
theorem routeExact (hx : x ∈ s.R) (hy : y ∈ s.R) :
    path A x y = c.routeAt u t s x y := by
  rw [path,armExact U prev A entry leave hx,armExact U prev A entry leave hy]
  rfl

#print axioms distinctPath
#print axioms followPath
#print axioms readUp
#print axioms trackExact
#print axioms rootExact
#print axioms traceValid
#print axioms expansion
#print axioms armExact
#print axioms routeExact
end ForestLine.Executable
