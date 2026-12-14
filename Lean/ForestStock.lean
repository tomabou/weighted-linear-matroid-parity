import ForestNoClock
/-!
# Telescoping across clocks: count dormant *blocks*, not their mass

An interior coordinate list can be reused under many enclosing cuts.
Charge its block name only once. This potential is a proof object:
the actual algorithm continues to use the cheap length bound.
-/
namespace ForestLine.Executable
open Lean.Grind ParityPrice ParityCode ParityGuard ParityUnits
variable {R F P : Type} {i j k t b y x r : Nat}

namespace Desk
variable {a z : Desk F P}

def compact : List Nat → List Nat
  | [] => []
  | n::ns => if n ∈ ns then compact ns else n::compact ns

theorem compactEq {xs : List Nat} : i ∈ compact xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    rw [compact]
    split
    next m =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    simp only [List.mem_cons,ih]

theorem compactNd (xs : List Nat) : (compact xs).Nodup := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    rw [compact]
    split
    · exact ih
    next m => exact List.nodup_cons.mpr ⟨fun e => m (compactEq.mp e),ih⟩

def waiting (a : Desk F P) := compact ((a.domain .idle).map a.s.g.block)

theorem waitingEq : k ∈ a.waiting ↔ ∃ i ∈ a.shelf.axes,
    a.s.g.role i = .idle ∧ a.s.g.block i = k := by
  simp only [waiting,compactEq,List.mem_map,domain,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨u,v⟩,w⟩
    exact ⟨i,u,v,w⟩
  rintro ⟨i,u,v,w⟩
  exact ⟨i,⟨u,v⟩,w⟩

theorem waitingCost (a : Desk F P) : a.waiting.length ≤ (a.domain .idle).length := by
  have sub : a.waiting ⊆ (a.domain .idle).map a.s.g.block := fun _ m => compactEq.mp m
  simpa only [waiting,List.length_map] using ParityForecast.distinct_cost (compactNd _) sub

theorem waitingSize {kids : List Nat}
    (q : ∀ k ∈ z.waiting, k ∈ a.waiting ∨ k ∈ kids) :
    z.waiting.length ≤ a.waiting.length + kids.length := by
  have sub : z.waiting ⊆ a.waiting ++ kids := fun k m => List.mem_append.mpr (q k m)
  simpa only [waiting,List.length_append] using ParityForecast.distinct_cost (compactNd _) sub

variable [Field F] [IntModule P] [LE P] [DecidableEq F] [DecidableEq P]
  {c : Cutout} {sc : Scalars P} {mark : Nat → Option Nat}

def stock (a : Desk F P) := 2*a.waiting.length + if a.meet.isSome then 1 else 0

omit [LE P] in
theorem stockBound (a : Desk F P) : a.stock ≤ 2*a.shelf.axes.length+1 := by
  apply Nat.le_trans _ a.limit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ a.waitingCost) _

omit [LE P] in
theorem released {kids : List Nat} (q : ∀ k ∈ z.waiting, k ∈ a.waiting ∨ k ∈ kids) :
    z.stock ≤ a.stock + (2*kids.length + 1) := by
  have bound := waitingSize q
  unfold stock; split <;> split <;> omega

omit [LE P] in
theorem afterClock (a : Desk F P) (δ : Lex P) :
    (a.bump δ).stock ≤ a.stock + 1 := by
  have eq : (a.bump δ).waiting = a.waiting := rfl
  rw [stock,stock,eq]
  split <;> split <;> omega

omit [Field F] [DecidableEq F] [IntModule P] [DecidableEq P] [LE P] in
theorem reduced (a : Desk F P) (p : Roster) (x y : Nat) :
    (a.wake p x y).waiting ⊆ a.waiting ∧ a.s.g.block y ∉ (a.wake p x y).waiting := by
  constructor
  · intro k m
    obtain ⟨i,inside,idle,key⟩ := waitingEq.mp m
    have out : a.s.g.block i ≠ a.s.g.block y :=
      fun e => (Discovery.inside (x:=x) (p:=p) e).2.2 idle
    exact waitingEq.mpr ⟨i,inside,(Discovery.off (x:=x) (p:=p) out).1.symm.trans idle,key⟩
  intro m
  obtain ⟨i,_,idle,key⟩ := waitingEq.mp m
  exact (Discovery.inside (a:=a) (p:=p) (x:=x) (i:=i) (y:=y) key).2.2 idle

omit [LE P] in
theorem stockWake (a : Desk F P) (p : Roster) (x y : Nat)
    (mem : y ∈ a.shelf.axes) (idle : a.s.g.role y = .idle) :
    (a.wake p x y).stock < a.stock := by
  have less : (a.wake p x y).waiting.length < a.waiting.length :=
    ParityFrontier.strict (compactNd _) (a.reduced p x y).1
      ⟨a.s.g.block y,waitingEq.mpr ⟨y,mem,idle,rfl⟩,(a.reduced p x y).2⟩
  unfold stock; split <;> split <;> omega

omit [DecidableEq F] [DecidableEq P] in
theorem waitingLocal {e : Response} (fresh : a.shelf.Fresh (a.tag c t b)) :
    (e.apply a c t b).waiting ⊆ a.waiting := by
  intro k m
  obtain ⟨i,axis,idle,key⟩ := waitingEq.mp m
  cases e with
  | fuse =>
    obtain ⟨old,quiet,_,keep⟩ := LiveState.idleOrigin fresh axis idle
    exact waitingEq.mpr ⟨i,old,quiet,keep.symm.trans key⟩
  | swing d r =>
    exact waitingEq.mpr ⟨i,axis,(LiveState.swingIdle (a:=a) (d:=d) (r:=r) idle).1,key⟩
  | scrub _ _ => exact waitingEq.mpr ⟨i,axis,idle,key⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem stockJoin (v : a.LiveState sc) (side : a.Oriented) (active : a.Facing sc mark)
    (h : a.meet = some (i,j)) (same : a.ancestorAt i = a.ancestorAt j) :
    (a.resolve mark i j).1.stock < a.stock := by
  have done := (v.resolved side active h same).2.2.1
  have sub : (a.resolve mark i j).1.waiting ⊆ a.waiting :=
    waitingLocal (e:=a.route mark (a.indexedFork i j)) (a.fresh _)
  have small : (a.resolve mark i j).1.waiting.length ≤ a.waiting.length := ParityForecast.distinct_cost (compactNd _) sub
  rw [stock,stock,done,h]
  simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte]
  omega

#print axioms compactEq
#print axioms compactNd
#print axioms waitingEq
#print axioms waitingCost
#print axioms waitingSize
#print axioms stockBound
#print axioms released
#print axioms afterClock
#print axioms reduced
#print axioms stockWake
#print axioms waitingLocal
#print axioms stockJoin
end Desk
end ForestLine.Executable
