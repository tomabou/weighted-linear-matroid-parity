import HitStep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Every successful neutral query is indexed by its idle endpoint. Orienting
the answers by sender recovers the complete ordered list of discoveries.
-/
namespace ExactHit
open Lean.Grind ParityGuard ParityUnits ParitySenderScan ParityExplore ParityCode

variable {F P Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  [DecidableEq Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
  {u : Input F P} {p : Panel F Q}

def orient (b : Frame Nat Nat Q) (e : Nat × Nat) :=
  if b.role e.1 = .idle then (e.2,e.1) else e

theorem asked (v : Valid u p) {s x : Nat}
    (o : Outside p.g s x) (plus : p.g.role s = .plus) (idle : p.g.role x = .idle)
    (hz : p.g.h s + p.g.h x = 0) (e : p.graph.edge s x) :
    request p x = some (s,x) ∧ check p.dual (s,x) = true := by
  have hv : -p.g.h x = p.g.h s := by grind
  have got := (covered (unique_from_paths (ParityForest.paths (forest p.units))) []
    p.pts (by simp)).2 s (v.live s plus) plus
  unfold Outside at o
  exact ⟨by simp [request,idle,hv,got,o],(test p.dual (dis v)).mpr e⟩

theorem forward (v : Valid u p) {x i j : Nat} (mx : x ∈ axis p)
    (h : NextScan.probe p.g (axis p) x = some (i,j))
    (neutral : (!NextScan.fav p.g (i,j)) = true) (read : NextScan.read p.M (i,j) = true) :
    request p x = some (orient p.g (i,j)) ∧ check p.dual (orient p.g (i,j)) = true := by
  have m : (i,j) ∈ NextScan.targets p.g (axis p) := List.mem_filterMap.mpr ⟨x,mx,h⟩
  obtain ⟨o,c,z,_⟩ := NextScan.sound m
  have e := tight v o (_root_.of_decide_eq_true read) z
  have orig := NextScan.origin h
  rcases c with ⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
  · simp [NextScan.fav,s,t] at neutral
  · simp [s] at orig
    rw [←orig]
    simpa [orient,s] using asked v o s t z e
  · simp [s] at orig
    rw [←orig]
    simpa [orient,s] using asked v (Ne.symm o) t s (by grind) (p.atlas.rev i j e)

omit [DecidableEq F] in
theorem requestShape {x s j : Nat} (a : request p x = some (s,j)) :
    j = x ∧ Outside p.g s x ∧ p.g.role s = .plus ∧ p.g.role x = .idle ∧
    p.g.h s + p.g.h x = 0 := by
  by_cases idle : p.g.role x = .idle
  · cases b : (byList p.g [] p.pts).sender (-p.g.h x) with
    | none => simp [request,idle,b] at a
    | some y =>
      have cmp := List.find?_some b
      have ⟨plus,h⟩ : p.g.role y = .plus ∧ p.g.h y = -p.g.h x :=
        _root_.of_decide_eq_true cmp
      by_cases same : p.g.block y = p.g.block x
      · simp [request,idle,b,same] at a
      · simp [request,idle,b,same] at a
        obtain ⟨rfl,rfl⟩ := a
        exact ⟨rfl,same,plus,idle,by grind⟩
  · simp [request,idle] at a

omit [DecidableEq F] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q] in
theorem actual (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false)
    {i j : Nat} (nz : p.M i j ≠ 0) (o : Outside p.g i j)
    (c : Converging p.g i j) (z : p.g.h i + p.g.h j = 0) :
    NextScan.probe p.g (axis p) (if p.g.role i = .idle then i else j) = some (i,j) := by
  have unique := unique_from_paths (ParityForest.paths (forest p.units))
  obtain ⟨mi,mj⟩ := v.support _ _ nz
  obtain ⟨pi,pj⟩ := pos _ _ nz
  have m : (i,j) ∈ NextScan.targets p.g (axis p) := NextScan.included unique
    (List.mem_append_left _ mi) (List.mem_append_right _ mj) pi pj o c z
  obtain ⟨x,_,h⟩ := List.mem_filterMap.mp m
  have eq : (if p.g.role i = .idle then i else j) = x := NextScan.origin h
  exact eq.symm ▸ h

theorem backward (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false)
    {x s j : Nat} (a : request p x = some (s,j)) (b : check p.dual (s,j) = true) :
    ∃ e, (NextScan.probe p.g (axis p) x = some e ∧ (!NextScan.fav p.g e) = true) ∧
      NextScan.read p.M e = true ∧ orient p.g e = (s,j) := by
  obtain ⟨rfl,o,plus,idle,z⟩ := requestShape a
  have e := (test p.dual (dis v)).mp b
  rcases ((p.dual.edge _ _).mp e).1 with nz|nz
  · have h := actual v pos nz.2.2 o (.inr (.inl ⟨plus,idle⟩)) z
    exact ⟨_,⟨by simpa [plus] using h,by simp [NextScan.fav,idle]⟩,
      decide_eq_true nz.2.2,by simp [orient,plus]⟩
  · have h := actual v pos nz.2.2 (Ne.symm o) (.inr (.inr ⟨idle,plus⟩)) (by grind)
    exact ⟨_,⟨by simpa [idle] using h,by simp [NextScan.fav,idle]⟩,
      decide_eq_true nz.2.2,by simp [orient,idle]⟩

theorem atIndex (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false)
    (x : Nat) (mx : x ∈ axis p) :
    (((NextScan.probe p.g (axis p) x).filter (fun e => !NextScan.fav p.g e)).filter
      (NextScan.read p.M)).map (orient p.g) =
    (request p x).filter (check p.dual) := by
  apply Option.ext
  rintro ⟨s,j⟩
  rw [Option.map_eq_some_iff,Option.filter_eq_some_iff]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    obtain ⟨h₁,h₂⟩ := Option.filter_eq_some_iff.mp h
    obtain ⟨hit,weak⟩ := Option.filter_eq_some_iff.mp h₁
    rw [←e]
    exact forward v mx hit weak h₂
  · rintro ⟨a,b⟩
    obtain ⟨e,⟨probe,neutral⟩,read,ord⟩ := backward v pos a b
    exact ⟨e,Option.filter_eq_some_iff.mpr
      ⟨Option.filter_eq_some_iff.mpr ⟨probe,neutral⟩,read⟩,ord⟩

theorem congrFilter {A : Type} {f g : Nat → Option A} {l : List Nat}
    (eq : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,eq _ List.mem_cons_self,
      ih (fun i h => eq _ (List.mem_cons_of_mem _ h))]

theorem ordered (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false) :
    ((((NextScan.targets p.g (axis p)).filter (fun e => !NextScan.fav p.g e)).filter
       (NextScan.read p.M)).map (orient p.g)) = (pending p).filter (check p.dual) := by
  simp only [NextScan.targets,pending,List.filter_filterMap,List.map_filterMap]
  exact congrFilter (atIndex v pos)

theorem agree (v : Valid u p)
    (pos : ∀ i j, p.M i j ≠ 0 → p.g.pos i = true ∧ p.g.pos j = false)
    {i j : Nat} (hit : NextScan.run p.g p.M (axis p) = some (i,j))
    (weak : ¬ Strong p.g i j) :
    discover p = some (i,j) ∨ discover p = some (j,i) := by
  have out := (NextScan.sound ((NextScan.ordered p.g (axis p)).mem_iff.mp
    (List.mem_of_find?_eq_some hit))).1
  unfold NextScan.run NextScan.queue at hit
  rw [List.find?_append] at hit
  cases h : ((NextScan.targets p.g (axis p)).filter (NextScan.fav p.g)).find?
      (NextScan.read p.M) with
  | none =>
    rw [h] at hit
    have neutral : ((NextScan.targets p.g (axis p)).filter
      (fun e => !NextScan.fav p.g e)).find? (NextScan.read p.M) = some (i,j) := hit
    have e : discover p = some (orient p.g (i,j)) := by
      rw [discover,←List.head?_filter,←ordered v pos,List.head?_map,List.head?_filter,neutral]
      rfl
    rw [e,orient]
    split
    · exact .inr rfl
    · exact .inl rfl
  | some q =>
    rw [h] at hit
    have eq : q = (i,j) := Option.some.inj hit
    subst q
    have both := (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2
    exact False.elim (weak ⟨out,_root_.of_decide_eq_true both⟩)

#print axioms asked
#print axioms forward
#print axioms requestShape
#print axioms actual
#print axioms backward
#print axioms atIndex
#print axioms congrFilter
#print axioms ordered
#print axioms agree
end ExactHit
