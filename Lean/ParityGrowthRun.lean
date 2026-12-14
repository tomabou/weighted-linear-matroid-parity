import ParityGrowth

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A whole single-line search, up to the first collision or the exhaustion
of all tight revelations. The search computes its own parent pointers.
A line with two possible gates at the same parent is discovered on one
gate. Its other gate then causes a same-root collision immediately.
-/
namespace ParityGrowthRun
open Lean.Grind ParityCode ParityGrowth ParityCollision ParityGuard ParityUnits
  ParityBR ParitySenderTrack ParitySenderPair ParityBud ParitySenderScan

variable {F P Q : Type} {u : Input F P} {B N : List Nat} {h : Nat → Q}
  {G : Graph Nat} {s : State} {i j k x y : Nat}

def install (s : State) (i j : Nat) : State where
  parent z := if z = j/2 then some i else s.parent z
  gate z := if z = j/2 then j else s.gate z
  depth z := if z = j/2 then s.depth (i/2)+1 else s.depth z

def fresh (u : Input F P) (B : List Nat) (h : Nat → Q) (s : State)
    (i j : Nat) : Prop :=
  (frame u B h s).role i = .plus ∧ (frame u B h s).role j = .idle ∧ j/2 ∈ ids u

theorem idle (f : fresh u B h s i j) :
    source B (j/2) = false ∧ s.parent (j/2) = none := by
  obtain ⟨_,ij,hj⟩ := f
  simp only [frame,if_pos hj] at ij
  grind

theorem otherLine (f : fresh u B h s i j) (sx : (frame u B h s).role x = .plus) :
    x/2 ≠ j/2 := by
  obtain ⟨sn,np⟩ := idle f
  have := (plus u B h s x).mp sx
  intro eq
  rw [eq,sn,np] at this
  simp at this

theorem stable (f : fresh u B h s i j) (sx : (frame u B h s).role x = .plus) :
    (frame u B h (install s i j)).role x = .plus := by
  rw [plus]
  simpa only [install,if_neg (otherLine f sx)] using (plus u B h s x).mp sx

theorem discover (a : Law u B h G s) (f : fresh u B h s i j) (e : G.edge i j) :
    Law u B h G (install s i j) := by
  constructor
  intro k r p
  by_cases target : k = j/2
  · subst k
    have ir : i = r := by simpa [install] using p
    subst r
    refine ⟨f.2.2,(idle f).1,by simp [install],by simpa [install] using e,stable f f.1,?_⟩
    simp [install,otherLine f f.1]
  · have old : s.parent k = some r := by simpa [install,target] using p
    obtain ⟨hk,nk,gk,ek,sr,lt⟩ := a.ok k r old
    refine ⟨hk,nk,?_,?_,stable f sr,?_⟩
    · simpa [install,target] using gk
    · simpa [install,target] using ek
    · simpa [install,target,otherLine f sr] using lt

def vacant (u : Input F P) (s : State) :=
  (ids u).filter (fun k => decide (s.parent k = none))

theorem descends (f : fresh u B h s i j) :
    (vacant u (install s i j)).length < (vacant u s).length := by
  have eq : vacant u (install s i j) = (vacant u s).filter (fun k => decide (k ≠ j/2)) := by
    rw [vacant,vacant,List.filter_filter]
    congr 1
    funext k
    by_cases e : k = j/2 <;> simp [install,e]
  rw [eq]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨j/2,List.mem_filter.mpr ⟨f.2.2,decide_eq_true (idle f).2⟩,by simp⟩

variable (c : Chart u B h G) (a : Law u B h G s)

def pts (u : Input F P) := ends (lines u)

/-- Search by complementary price. One oriented entry is checked per
    neutral endpoint, even if that endpoint has many neighbors. -/
def invite (c : Chart u B h G) (s : State) (j : Nat) : Option (Nat × Nat) := do
  if (frame u B h s).role j ≠ .idle then return ← none
  let i ← (pts u).find? (fun i =>
    decide ((frame u B h s).role i = .plus ∧ c.value (h i) + c.value (h j) = c.shift))
  return (i,j)

def waiting (c : Chart u B h G) (s : State) := (pts u).filterMap (invite c s)

theorem linear : (waiting c s).length + (queries (atlas c a) (pts u)).length ≤ 2*(pts u).length :=
  by have h₁ : (waiting c s).length ≤ (pts u).length := List.length_filterMap_le _ _
     have h₂ := ParitySenderScan.linear (atlas c a) (pts u)
     omega

theorem valid (m : (i,j) ∈ waiting c s) : fresh u B h s i j := by
  obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp m
  by_cases eq : (frame u B h s).role k = .idle
  · cases p : (pts u).find? (fun x =>
        decide ((frame u B h s).role x = .plus ∧ c.value (h x) + c.value (h k) = c.shift)) with
    | none => simp only [invite,eq,p] at e; simp at e
    | some x =>
      have hit := List.find?_some p
      have z := _root_.of_decide_eq_true hit
      simp only [invite,eq,p] at e; simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨z.1,eq,(live_iff u _).mp hk⟩
  · simp [invite,eq] at e

include a in
theorem listed (f : fresh u B h s i j) (e : G.edge i j) : (i,j) ∈ waiting c s := by
  have eq : (pts u).find? (fun x => decide ((frame u B h s).role x = .plus ∧
      c.value (h x) + c.value (h j) = c.shift)) = some i := by
    apply find_unique (live u B h s i f.1)
    · exact decide_eq_true ⟨f.1,c.paired _ _ (otherLine f f.1) e⟩
    · intro z _ hit
      obtain ⟨sz,code⟩ := _root_.of_decide_eq_true hit
      have eq := c.paired _ _ (otherLine f f.1) e
      exact ParitySender.same (forest (units c a)) sz f.1
        (show c.value (h z) = c.value (h i) by omega)
  refine List.mem_filterMap.mpr ⟨j,(live_iff u _).mpr f.2.2,?_⟩
  simp only [invite,f.2.1,eq]; simp

variable [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q] [DecidableEq Q]
  {M : Nat → Nat → F}
  (d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q)
  (off : ∀ i ∈ B, i ∉ N)

def grow (d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q) (c : Chart u B h G)
    (off : ∀ i ∈ B, i ∉ N) : Nat → (s : State) → Law u B h G s → State
  | 0, s, _ => s
  | n+1, s, a =>
    match find (atlas c a) d (pts u) with
    | some _ => s
    | none =>
      match eq : (waiting c s).find? (check d) with
      | none => s
      | some (i,j) =>
        grow d c off n (install s i j)
          (discover a (valid c (List.mem_of_find?_eq_some eq)) ((test d off).mp (List.find?_some eq)))

def Done (d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q)
    (c : Chart u B h G) (a : Law u B h G s) :=
  (∃ x y, find (atlas c a) d (pts u) = some (x,y)) ∨
  (find (atlas c a) d (pts u) = none ∧ (waiting c s).find? (check d) = none)

inductive Trace (d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q)
    (c : Chart u B h G) : State → State → Prop where
  | endAt {s : State} (a : Law u B h G s) (stop : Done d c a) : Trace d c s s
  | reveal {s t : State} (a : Law u B h G s) {i j : Nat}
      (no : find (atlas c a) d (pts u) = none)
      (eq : (waiting c s).find? (check d) = some (i,j))
      (rest : Trace d c (install s i j) t) : Trace d c s t

theorem total (n : Nat) (room : (vacant u s).length ≤ n) :
    Trace d c s (grow d c off n s a) := by
  induction n generalizing s with
  | zero =>
    rw [grow]
    apply Trace.endAt a
    cases e : find (atlas c a) d (pts u) with
    | some z => exact .inl ⟨z.1,z.2,e⟩
    | none =>
      refine .inr ⟨e,?_⟩
      cases f : (waiting c s).find? (check d) with
      | none => rfl
      | some z =>
        obtain ⟨i,j⟩ := z
        have := descends (valid c (List.mem_of_find?_eq_some f))
        omega
  | succ n ih =>
    rw [grow]
    split
    · rename_i p hp
      exact .endAt a (.inl ⟨p.1,p.2,hp⟩)
    · rename_i no
      split
      · rename_i eq
        exact .endAt a (.inr ⟨no,eq⟩)
      · rename_i i j eq
        have f := valid c (List.mem_of_find?_eq_some eq)
        exact .reveal a no eq (ih (discover a f ((test d off).mp (List.find?_some eq)))
          (by have := descends f; omega))

theorem stop {t : State} (tr : Trace d c s t) : ∃ b : Law u B h G t, Done d c b := by
  induction tr with
  | endAt b e => exact ⟨b,e⟩
  | reveal _ _ _ _ ih => exact ih

def search (d : ParityTight.Dual G (ParityNonzero.edge M B N) Nat Q) (c : Chart u B h G)
    (off : ∀ i ∈ B, i ∉ N) :=
  grow d c off (ids u).length start (initial u B h G)

theorem complete : Trace d c start (search d c off) :=
  total c (initial u B h G) d off _ (List.length_filter_le _ _)

#print axioms idle
#print axioms otherLine
#print axioms stable
#print axioms discover
#print axioms descends
#print axioms linear
#print axioms valid
#print axioms listed
#print axioms total
#print axioms stop
#print axioms complete
end ParityGrowthRun
