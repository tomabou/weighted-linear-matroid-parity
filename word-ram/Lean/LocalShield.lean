import LocalQueue
/-! Stability of shielded interior endpoints under arbitrary disjoint or ancestor edits, and their production by normalized birth. -/
namespace LocalShield
open LocalSplice
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildLive RebuildLimbs RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan
  RebuildVirtual RebuildGraftDual RebuildSlack RebuildPartition RebuildGraft RebuildMachine
  RebuildHistory RebuildProgram RebuildFamily RebuildBorderShape RebuildBirth RebuildBorder
  RebuildRep RebuildSupport LocalMarks LocalDiscover LocalPick LocalGrowth LocalProgram
  LocalUnits LocalReserve LocalDriver

variable {F P : Type} [Field F] [IntModule P] [LE P] [LT P]
  {s : State F P} {H J : Nat} {rs : List Nat} {d : Scores}
  {x y : Nat} {w : World}
  {b c : State F P} {f g : Nat → Nat} {B N ks : List Nat} {j k : Nat}
open LocalOne RebuildGateMove RebuildGateBirth RebuildSegment
variable {M : Nat → Nat → F} {i : Nat}

structure Inner (s : State F P) (J x : Nat) : Prop where
  real : x ∈ ends s.w.G
  inside : s.w.S J x = true
  marked : tie s (tip s.w J) x
  shield : ∀ i, Touch s.M x i → s.w.S J i = true

def Uniform (w : World) (J k : Nat) :=
  ∃ t, ∀ i, w.S J i = true → w.S k i = t ∧ ¬slot w k i

theorem protect (a : J ∈ w.keys) (b : k ∈ w.keys) (ne : J ≠ k)
    (p : Pending w J k) : Uniform w J k := by
  rcases p with low|apart
  · exact ⟨true,fun i h => ⟨low i h,fun sl => Bool.false_ne_true
      ((ancestorNot b a ne.symm low sl).symm.trans h)⟩⟩
  refine ⟨false,fun i h => ⟨apart i h,?_⟩⟩
  intro sl
  have t := (sameSide a b ne (tipSlot w k) sl).trans h
  exact Bool.false_ne_true ((apart _ t).symm.trans (sides b).1)

theorem oppositeSide (u : Uniform w J k) (hi : w.S J x = true) {t : Bool}
    (ax : Side w k t x) (ay : Side w k (!t) y) : w.S J y ≠ true := by
  intro hy
  obtain ⟨_,p⟩ := u
  have a := ax.resolve_right (p _ hi).2
  have b := ay.resolve_right (p _ hy).2
  have eq := (p _ hi).1.trans (p _ hy).1.symm
  cases t <;> grind

theorem noImpulse (u : Uniform w J k) (hi : w.S J x = true)
    (sh : ∀ i, Touch M x i → w.S J i = true) :
    ¬(Impulse w k M x y ∨ Impulse w k M y x) := by
  have off : ¬slot w k x := by
    obtain ⟨_,p⟩ := u
    exact (p _ hi).2
  rintro (⟨a,_,l,_⟩|⟨_,a,_,r⟩)
  · obtain ⟨v,h,e⟩ := l.resolve_left off
    exact oppositeSide u hi a h (sh _ e)
  obtain ⟨v,h,e⟩ := r.resolve_left off
  exact oppositeSide u hi a h (sh _ e)

theorem fixedBy (u : Uniform w J k) (hi : w.S J x = true)
    (sh : ∀ i, Touch M x i → w.S J i = true)
    {N : Nat → Nat → F}
    (l : N x y ≠ M x y → Impulse w k M x y ∨ Impulse w k M y x)
    (r : N y x ≠ M y x → Impulse w k M y x ∨ Impulse w k M x y) :
    Touch N x y ↔ Touch M x y := by
  have left : N x y = M x y := Classical.byContradiction fun h => noImpulse u hi sh (l h)
  have right : N y x = M y x := Classical.byContradiction fun h => noImpulse u hi sh (r h).symm
  rw [Touch,Touch,left,right]

variable [DecidableEq F] [DecidableEq P] (e : Entrance s rs H d)

theorem insidePivot : (base e).w.S (key s) e.g = true :=
  (oldAt e (inPanel e.work.active.valid e.link).2).trans e.inside

theorem outsidePivot : (base e).w.S (key s) e.r = false :=
  (oldAt e (inPanel e.work.active.valid e.link).1).trans e.outside

theorem shieldPivot (p : (ends s.w.G).Perm (B++N)) (a : Axis s B N)
    (out : (result e).w.S (key s) i = false) : ¬Touch (result e).M e.g i := by
  have ing := insidePivot e
  have split := (legal e).split
  have m := pivot e
  have nd := List.nodup_append.mp ((RebuildRep.concat (s:=result e) p).nodup_iff.mpr
    (result e).w.labels)
  have ax := supports e a
  have ax0 : Axis (base e) B N := LocalReserve.axis a
  change (base e).w.S (key s) i = false at out
  cases hr : (base e).w.S (key s) (R (base e) (key s))
  · have hc : (base e).w.S (key s) (C (base e) (key s)) = true := by grind
    simp only [hr,Bool.false_eq_true,↓reduceIte] at m
    have ap := grow (ext e).toExt (ax0 _ _ m)
    rintro (l|r)
    · apply l
      change createMatrix (base e) (key s) e.r e.g e.g i = 0
      rw [createMatrix,hr,Bool.not_false,ParityInsert.transpose]
      exact (ParityInsert.clears_entry (M:=ParityProjection.turn (base e).M)
        (r:=e.r) (g:=e.g) m ing out (by grind) (by grind)).1
    exact nd.2.2 _ ap.1 _ (ax _ _ r).2 rfl
  have hc : (base e).w.S (key s) (C (base e) (key s)) = false := by grind
  simp only [hr,↓reduceIte] at m
  have ap := grow (ext e).toExt (ax0 _ _ m)
  rintro (l|r)
  · exact nd.2.2 _ (ax _ _ l).1 _ ap.2 rfl
  apply r
  change createMatrix (base e) (key s) e.r e.g i e.g = 0
  rw [createMatrix,hr,Bool.not_true]
  exact (ParityInsert.clears_entry m ing out (by grind) (by grind)).1

theorem tipEdge : Touch (result e).M (tip (result e).w (key s)) e.g := by
  have out := outsidePivot e
  have ing := insidePivot e
  have split := (legal e).split
  have m := pivot e
  cases hr : (base e).w.S (key s) (R (base e) (key s))
  · have hc : (base e).w.S (key s) (C (base e) (key s)) = true := by grind
    simp only [hr,Bool.false_eq_true,↓reduceIte] at m
    right
    have eq : tip (result e).w (key s) = C (base e) (key s) :=
      ite_eq_right (by rw [show (result e).w.S (key s) ((result e).w.t (key s)).1 = false from hr]; decide)
    rw [eq]
    change createMatrix (base e) (key s) e.r e.g e.g (C (base e) (key s)) ≠ 0
    rw [createMatrix,hr,Bool.not_false,ParityInsert.transpose,
      (ParityInsert.clears_entry (M:=ParityProjection.turn (base e).M)
        (r:=e.r) (g:=e.g) (t:=C (base e) (key s)) (d:=R (base e) (key s))
        m ing out (by grind) (by grind)).2]
    grind
  have hc : (base e).w.S (key s) (C (base e) (key s)) = false := by grind
  simp only [hr,↓reduceIte] at m
  left
  have eq : tip (result e).w (key s) = R (base e) (key s) := ite_eq_left hr
  rw [eq]
  change createMatrix (base e) (key s) e.r e.g (R (base e) (key s)) e.g ≠ 0
  rw [createMatrix,hr,Bool.not_true,
    (ParityInsert.clears_entry (t:=R (base e) (key s)) (d:=C (base e) (key s))
      m ing out (by grind) (by grind)).2]
  grind

#print axioms protect
#print axioms oppositeSide
#print axioms noImpulse
#print axioms fixedBy
#print axioms insidePivot
#print axioms outsidePivot
#print axioms shieldPivot
#print axioms tipEdge

end LocalShield
