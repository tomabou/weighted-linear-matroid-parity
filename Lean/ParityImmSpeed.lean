import ParityImmFrame
import ParityClipInitial

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Velocity after the immediate double contact. The external bud receives
a positive price increment. The hidden tip, the old gate and the other
real endpoint move through the new cut. No restriction to a live-axis
domain is necessary for the height identity.
-/
namespace ImmSpeed
open Lean.Grind ParityCode ParityGuard ParityClipRay ParityGrowthSolve
  ParityPriceMotion ParityBud ParityCollision ParityDefect ImmReady ImmFrame

variable {F P : Type} (u : Input F P) [Field F] [DecidableEq F]
  (t : ParityInit.Table Nat F) (z : Result P) (g a : Nat)

def vert (i : Nat) : Role :=
  if i = D u then .minus
  else if i = T u ∨ i = g ∨ i = a then .idle
  else ParityClipInitial.dir u t z.forest i

variable [IntModule P]

def velocity (xs : List Nat) (i : Nat) : Role :=
  if i = T u ∨ i = g then .plus else (frame u t z g a xs).role i

variable [LE P] {t z g a} {r : Nat} (b : Ready u t z r g a) (xs : List Nat)
include b

theorem clear (i : Nat) (m : i ∈ [T u,D u,g,a]) : i/2 ∉ cuts u t := by
  intro h
  have e := b.off _ h i m
  simp [S] at e

theorem old (k : Nat) (hk : k ∈ cuts u t) : ImmDual.sets S (T u) g a k = S k :=
  if_neg (fun (e : k=g/2) => clear u b g (by simp) (e ▸ hk))

theorem old_active (i : Nat) :
    active (ImmDual.sets S (T u) g a) (fun _ => .minus) (cuts u t) i =
      if i/2 ∈ cuts u t then [Role.minus] else [] := by
  rw [←ParityClipInitial.active_cut _ (nodup u t)]
  unfold active
  congr 1
  exact List.filter_congr (fun k hk => by rw [old u b k hk])

theorem member (i : Nat) : i/2 = g/2 ↔ i = g ∨ i = a := by
  have := b.data.ga
  have := b.data.together
  omega

theorem dummy : vert u t z g a (D u) = .minus ∧ vert u t z g a (T u) = .idle := by
  have ne : T u ≠ D u := by have := b.nd; simp at this; grind
  simp [vert,ne]

theorem interior (i : Nat) (eq : (frame u t z g a xs).block i = (frame u t z g a xs).block (D u))
    (ne : i ≠ D u) : i = T u ∨ i = g ∨ i = a := by
  rw [bud] at eq
  by_cases e : i = T u
  · exact .inl e
  · simp only [frame,e,ne,or_self,↓reduceIte] at eq
    exact .inr ((member u b i).mp eq)

theorem fixed (i : Nat) (eq : (frame u t z g a xs).block i = (frame u t z g a xs).block (D u))
    (ne : i ≠ D u) : vert u t z g a i = .idle := by
  rw [vert,if_neg ne,if_pos (interior u b xs i eq ne)]

theorem freeze (i j : Nat)
    (eqi : (frame u t z g a xs).block i = (frame u t z g a xs).block (D u))
    (eqj : (frame u t z g a xs).block j = (frame u t z g a xs).block (D u))
    (nei : i ≠ D u) (nej : j ≠ D u) (k : Nat) (hk : k ∈ g/2 :: cuts u t)
    (sep : ImmDual.sets S (T u) g a k i ≠ ImmDual.sets S (T u) g a k j) : False := by
  have x := interior u b xs i eqi nei
  have y := interior u b xs j eqj nej
  apply sep
  rcases List.mem_cons.mp hk with same|m
  · simp [ImmDual.sets,same,ImmDual.inside,x,y]
  · rw [old u b k m,b.off k m i (by simp; grind),b.off k m j (by simp; grind)]

theorem exposed (i : Nat)
    (hi : i ∈ D u :: (ends (lines u)).filter (fun j => decide (j ≠ g))) :
    velocity u t z g a xs i = (frame u t z g a xs).role i := by
  rw [velocity]
  apply if_neg
  rcases List.mem_cons.mp hi with rfl|live
  · have h := b.nd
    simp at h
    grind
  · obtain ⟨m,ne⟩ := List.mem_filter.mp live
    exact fun e => e.elim (fun f => fresh u i (.inl f) m) (by simpa using ne)

theorem speed (i : Nat) :
    Speed (ImmDual.sets S (T u) g a) (g/2::cuts u t) (fun _ => .minus)
      (vert u t z g a) (velocity u t z g a xs) i := by
  have e : active (ImmDual.sets S (T u) g a) (fun _ => .minus) (g/2::cuts u t) i =
      if i = T u ∨ i = g ∨ i = a then [Role.minus]
      else if i/2 ∈ cuts u t then [Role.minus] else [] := by
    have p := old_active u b i
    unfold active at p ⊢
    rw [List.filter_cons]
    by_cases m : i = T u ∨ i = g ∨ i = a
    · have no := clear u b i (by simp; grind)
      rw [if_neg no] at p
      have mem : ImmDual.sets S (T u) g a (g/2) i = true := by
        simp [ImmDual.sets,ImmDual.inside,m]
      simp only [mem,↓reduceIte,m]
      exact congrArg (List.cons Role.minus) p
    · have no : ImmDual.sets S (T u) g a (g/2) i = false := by
        simp [ImmDual.sets,ImmDual.inside,m]
      simp only [no,Bool.false_and,Bool.false_eq_true,↓reduceIte,if_neg m]
      exact p
  unfold Speed
  rw [e]
  by_cases m : i = T u ∨ i = g ∨ i = a
  · have ne : i ≠ D u := by have := b.nd; simp at this; grind
    refine .inr ⟨.minus,if_pos m,by rw [vert,if_neg ne,if_pos m],?_⟩
    rw [velocity]
    split
    · rfl
    have ia : i = a := by grind
    rw [ia,realRole u _ _ _ _ _ _ b.data.memA]
    exact b.data.sa
  rw [if_neg m]
  by_cases d : i = D u
  · have no := clear u b i (by simp [d])
    refine .inl ⟨if_neg no,?_⟩
    rw [d,velocity,if_neg (by grind),budRole,(dummy u b).1]
  have n : ¬(i=T u ∨ i=g) := by grind
  rw [velocity,if_neg n,vert,if_neg d,if_neg m]
  have same : (frame u t z g a xs).role i = ParityClipInitial.vel u t z.forest i :=
    if_neg d
  rw [same]
  have h := ParityClipInitial.direction u t z.forest i
  rw [Speed,ParityClipInitial.active_cut _ (nodup u t)] at h
  exact h

theorem unchanged (i : Nat) (hi : i ∈ ends (lines u)) (e : i/2 ≠ g/2) :
    vert u t z g a i = ParityClipInitial.dir u t z.forest i := by
  rw [vert,if_neg (fun h => fresh u i (.inr h) hi)]
  exact if_neg (fun h => h.elim (fun x => fresh u i (.inl x) hi) (fun y => e ((member u b i).mpr y)))

theorem normal (e : Nat × Nat) (he : e ∈ lines u) (src : single t.B e = true) :
    e.1/2 ≠ g/2 := by
  intro eq
  have m := b.data.normal
  rw [←eq,ParityGrowth.source,(circ u he).1] at m
  exact Bool.false_ne_true (m.symm.trans src)

theorem source (e : Nat × Nat) (he : e ∈ lines u) (src : single t.B e = true)
    (i : Nat) (hi : i=e.1 ∨ i=e.2) :
    vert u t z g a i =
      if ((cuts u t).filter (fun k => ImmDual.sets S (T u) g a k e.1)).isEmpty
      then .plus else .idle := by
  have ne := normal u b e he src
  have eq : i/2 = e.1/2 := by
    rcases hi with rfl|rfl
    · rfl
    · exact (real u he).symm
  have same : (cuts u t).filter (fun k => ImmDual.sets S (T u) g a k e.1) =
      (cuts u t).filter (fun k => S k e.1) :=
    List.filter_congr (fun k hk => by rw [old u b k hk])
  rw [unchanged u b _ (ParityTight.ends_iff.mpr ⟨e,he,hi⟩) (fun h => ne (eq.symm.trans h)),same]
  exact ParityClipInitial.source_dir u t z.forest he src i hi

variable [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] (sc : Scalars P) (w : Certificate u sc t z)
include w in
theorem pair (e : Nat × Nat) (he : e ∈ lines u) (norm : single t.B e = false) :
    rate (vert u t z g a e.1) + rate (vert u t z g a e.2) = 0 := by
  have l : e.1 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨e,he,.inl rfl⟩
  have r : e.2 ∈ ends (lines u) := ParityTight.ends_iff.mpr ⟨e,he,.inr rfl⟩
  have eq := real u he
  by_cases m : e.1/2 = g/2
  · have f (i : Nat) (hi : i ∈ ends (lines u)) (gap : i/2=g/2) :
        vert u t z g a i = .idle := by
      apply fixed u b [] i
      · rw [names u _ _ _ _ _ _ hi,bud]; exact gap
      · exact fun e => fresh u _ (.inr e) hi
    rw [f _ l m,f _ r (eq.symm.trans m)]
    rfl
  rw [unchanged u b _ l m,unchanged u b _ r (fun e => m (eq.trans e))]
  exact ParityClipInitial.balanced u t z.forest w.law he norm

#print axioms clear
#print axioms old
#print axioms old_active
#print axioms member
#print axioms dummy
#print axioms interior
#print axioms fixed
#print axioms freeze
#print axioms exposed
#print axioms speed
#print axioms unchanged
#print axioms normal
#print axioms source
#print axioms pair
end ImmSpeed
