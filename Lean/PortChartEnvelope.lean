import PortChartTrim
import ForestNeck

/-!
# Deterministic route through the selected old blocks

The exterior unit is never duplicated. With different outlets the
front block is moved into *both* lists of options, and only one
copy can occur in a realized route. If the first branch is empty,
the code still reads the actual next nonempty branch.
-/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
open ForestLine.Executable (Cutout Fork pointOn)
variable {Q : Type} {g : Frame Nat Nat Q} {u : Units g Nat} {c : Cutout}
  {G : Graph Nat} {v w x y r i j z k : Nat} {as bs W J xs ys : List Nat}
  {A : Atlas u G}

def left (c : Cutout) := if c.i=c.j then c.xs else c.i::c.xs
def right (c : Cutout) := if c.i=c.j then c.ys else c.j::c.ys

def side (a : Frame Nat Nat Q) (s t : List Nat) (w : Nat) :=
  let diff := fun i=>decide (a.block i≠a.block w)
  if a.role w=.plus then (s.takeWhile diff)++[w] else t++s.dropWhile diff

def choose (a : Frame Nat Nat Q) (c : Cutout) (w : Nat) :=
  if a.block w∈(left c).map a.block then side a (left c) (right c) w
  else side a (right c) (left c) w

theorem stopAt (h : (xs++z::ys).map g.block |>.Nodup) (eq : g.block z=g.block w) :
    let diff := fun i => decide (g.block i≠g.block w)
    (xs++z::ys).takeWhile diff=xs ∧ (xs++z::ys).dropWhile diff=z::ys := by
  induction xs with
  | nil => simp [eq]
  | cons j xs ih =>
    have q := List.nodup_cons.mp h
    have ne : g.block j≠g.block w :=
      fun e=>q.1 (List.mem_map.mpr ⟨z,List.mem_append_right _ List.mem_cons_self,eq.trans e.symm⟩)
    obtain ⟨a,b⟩ := ih q.2
    simp at a b
    simp [ne,a,b]

theorem splitAt (l : Way u r (xs++z::ys) x) :
    (∃ v,Way u r xs v ∧ u.prev (g.block z)=some v) ∧ Way u z ys x := by
  induction xs generalizing r with
  | nil =>
    cases l with
    | next s e l => exact ⟨⟨_,.last (u.parent _ _ s e).1,e⟩,l⟩
  | cons a xs ih =>
    cases l with
    | next s e l =>
      obtain ⟨⟨v,p,q⟩,last⟩ := ih l
      exact ⟨⟨v,.next s e p,q⟩,last⟩

theorem weightedLeft (f : Fork u x y c) (p : c.parent g.block u.prev=some r) :
    Way u r (left c) x ∧ Way u r (right c) y := by
  unfold Cutout.parent at p
  by_cases same : c.i=c.j
  · rw [ite_eq_left same] at p
    have ir := Option.some.inj p
    rw [left,right,ite_eq_left same,ite_eq_left same]
    exact ⟨ir ▸ f.left,(same.symm.trans ir) ▸ f.right⟩
  rw [ite_eq_right same] at p
  rw [left,right,ite_eq_right same,ite_eq_right same]
  exact ⟨.next (start f.left) p f.left,.next (start f.right) (f.share ▸ p) f.right⟩

theorem selection (f : Fork u x y c) :
    k∈c.keys g.block ↔ k∈(left c).map g.block ∨ k∈(right c).map g.block := by
  by_cases same : c.i=c.j <;>
    simp only [left,right,Cutout.keys,List.map_append,List.map_reverse,
      List.mem_append,List.mem_reverse,same,↓reduceIte,List.map_cons,List.mem_cons] <;>
    have := f.share <;> grind

theorem crossing (f : Fork u x y c) (ml : k∈(left c).map g.block)
    (mr : k∈(right c).map g.block) : k=g.block c.neck := by
  have nd := f.unique
  rw [List.map_append,List.map_reverse,List.nodup_append] at nd
  have no : k∈c.xs.map g.block → k∉c.ys.map g.block :=
    fun l m=>nd.2.2 _ l _ (List.mem_reverse.mpr m) rfl
  by_cases same : c.i=c.j
  · rw [left,ite_eq_left same] at ml
    rw [right,ite_eq_left same] at mr
    exact False.elim (no ml mr)
  rw [left,ite_eq_right same,List.map_cons,List.mem_cons] at ml
  rw [right,ite_eq_right same,List.map_cons,List.mem_cons] at mr
  rw [Cutout.neck,ite_eq_right same]
  have := f.share
  grind

theorem neckFirst (f : Fork u x y c) (m : k∈c.keys g.block) :
    u.depth (g.block c.neck) ≤ u.depth k ∨ c.i=c.j := by
  by_cases e : c.i=c.j
  · exact .inr e
  have z := f.upper m
  left
  simpa only [Cutout.neck,Cutout.height,ite_eq_right e] using z

structure Twin (u : Units g Nat) (r x y : Nat) (xs ys : List Nat) (c : Cutout) : Prop where
  first : Way u r xs x
  other : Way u r ys y
  focus : ∀k,k∈c.keys g.block ↔ k∈xs.map g.block ∨ k∈ys.map g.block
  overlap : ∀ k∈xs.map g.block,k∈ys.map g.block →
    k=g.block c.neck ∧ ∀ j∈xs.map g.block, u.depth k≤u.depth j

theorem chamber (f : Fork u x y c) (p : c.parent g.block u.prev=some r) :
    Twin u r x y (left c) (right c) c ∧ Twin u r y x (right c) (left c) c := by
  have ok (k : Nat) (l : k∈(left c).map g.block) (m : k∈(right c).map g.block) :
      k=g.block c.neck ∧ ∀ j∈c.keys g.block,u.depth k≤u.depth j := by
    have e := crossing f l m
    refine ⟨e,fun j mj => ?_⟩
    rw [e]
    apply (neckFirst f mj).resolve_right
    intro same
    rw [left,ite_eq_left same] at l
    rw [right,ite_eq_left same] at m
    have nd := f.unique
    rw [List.map_append,List.map_reverse,List.nodup_append] at nd
    exact nd.2.2 _ l _ (List.mem_reverse.mpr m) rfl
  obtain ⟨a,b⟩ := weightedLeft f p
  exact ⟨⟨a,b,fun _=>selection f,fun k l m=>⟨(ok k l m).1,fun j h=>
    (ok k l m).2 _ ((selection f).mpr (.inl h))⟩⟩,
    ⟨b,a,fun _=>(selection f).trans or_comm,fun k m l=>⟨(ok k l m).1,fun j h=>
      (ok k l m).2 _ ((selection f).mpr (.inr h))⟩⟩⟩

open ParityGrowthFork

theorem Twin.reverseDistinct {us : List Nat} (s : Twin u r x y (us++z::xs) ys c)
    (away : g.block z≠g.block c.neck) :
    ((r::ys).map g.block ++ (z::xs).map g.block).Nodup := by
  have first := s.first
  obtain ⟨_,rest⟩ := splitAt first
  have sub (k : Nat) (m : k∈(z::xs).map g.block) :
      k∈(us++z::xs).map g.block := by
    rw [List.map_append]
    exact List.mem_append_right _ m
  have zf : g.block z∈(us++z::xs).map g.block := sub _ List.mem_cons_self
  have second : ((z::xs).map g.block).Nodup :=
    List.nodup_cons.mpr ⟨fun h=>Nat.lt_irrefl _ (higherThan rest h),simple rest⟩
  have outer : ((r::ys).map g.block).Nodup :=
    List.nodup_cons.mpr ⟨fun h=>Nat.lt_irrefl _ (higherThan s.other h),simple s.other⟩
  refine List.nodup_append.mpr ⟨outer,second,?_⟩
  rintro k mk j mj rfl
  rcases List.mem_cons.mp mk with eq|past
  · subst k
    exact Nat.lt_irrefl _ (higherThan first (sub _ mj))
  have overlap := s.overlap k (sub _ mj) past
  rcases List.mem_cons.mp mj with eq|after
  · exact away (eq.symm.trans overlap.1)
  exact Nat.not_le.mpr (higherThan rest after) (overlap.2 _ zf)

#print axioms stopAt
#print axioms splitAt
#print axioms weightedLeft
#print axioms selection
#print axioms crossing
#print axioms neckFirst
#print axioms chamber
#print axioms Twin.reverseDistinct
end PortChart.Exit.Branch
