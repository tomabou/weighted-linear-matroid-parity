import ForestAfterFold

/-!
Re-read either common-root arm in any valid panel from the two
arrays of owner and predecessor indices, with a length determined by
the physical roster. No stored depth or ranking oracle is used.
-/
namespace ForestLine.Executable
open Lean.Grind ParityCode ParityExplore ParityGuard ParityUnits
  ParitySenderTrack ParityGrowthFork

def climbArray (f : Nat → Nat) (prev : Nat → Option Nat) :
    Nat → Nat → List Nat → Nat × List Nat
  | 0,x,a => (x,a)
  | n+1,x,a =>
    match prev (f x) with
    | none => (x,a)
    | some y => climbArray f prev n y (x::a)

def indexedFork (f : Nat → Nat) (prev : Nat → Option Nat) (R : List Nat) (x y : Nat) :=
  let l := climbArray f prev (R.length+1) x []
  let r := climbArray f prev (R.length+1) y []
  trim f l.1 r.1 l.2 r.2

variable {Q : Type} {g : Frame Nat Nat Q} {b : Units g Nat} {x y i : Nat} {xs : List Nat}

theorem steps (p : Way b i xs x) : (i::xs).Nodup := by
  induction p with
  | last => simp
  | @next i j js _ sj e parent ih =>
    exact List.nodup_cons.mpr ⟨fun m => Nat.lt_irrefl _
      (higherThan (.next sj e parent) (List.mem_map_of_mem m)),ih⟩

theorem climbed (p : Way b i xs x) (n : Nat) (bound : xs.length ≤ n) (a : List Nat) :
    climbArray g.block b.prev n x a =
      climbArray g.block b.prev (n-xs.length) i (xs++a) := by
  induction p with
  | last => simp
  | @next _ _ js _ _ link _ ih =>
    rw [List.length_cons] at bound
    rw [ih (by omega),show n-js.length = (n-js.length - 1)+1 by omega,
      climbArray,link,List.length_cons,List.cons_append,Nat.sub_sub]

variable {F P : Type} [Field F] [IntModule Q] [LE Q] [LT Q]
  {p : Panel F Q} {u : Input F P}

theorem tableTrack (v : Valid u p) (sx : p.g.role x = .plus) :
    climbArray p.g.block p.units.prev (p.pts.length+1) x [] = track p.units x := by
  obtain ⟨root,route⟩ := generated p.units sx
  generalize e : track p.units x = a at root route ⊢
  obtain ⟨i,l⟩ := a
  change Way p.units i l x at route
  change p.units.prev (p.g.block i) = none at root
  have sub : (i::l) ⊆ p.pts := by
    intro j h
    rcases List.mem_cons.mp h with rfl|m
    · exact v.live _ (ParitySenderTrack.start route)
    exact v.live _ (pointOn route m)
  have lim := ParityDefect.subset_bound (steps route) sub
  rw [List.length_cons] at lim
  rw [climbed route _ (by omega),show p.pts.length+1-l.length =
    (p.pts.length+1-l.length-1)+1 by omega,climbArray,root,List.append_nil]

def codedFork (p : Panel F Q) := indexedFork p.g.block p.units.prev p.pts

variable [DecidableEq F] [DecidableEq Q]

theorem commonFork (v : Valid u p) (hit : meet p = some (x,y))
    (same : root p.units x = root p.units y) : Fork p.units x y (codedFork p x y) := by
  obtain ⟨d,sx,sy⟩ := (ParitySenderScan.found p.atlas p.dual (dis v) hit).1
  simp only [codedFork,indexedFork,tableTrack v sx,tableTrack v sy]
  exact trimFork (generated p.units sx).2 (generated p.units sy).2 same d

#print axioms steps
#print axioms climbed
#print axioms tableTrack
#print axioms commonFork

end ForestLine.Executable
