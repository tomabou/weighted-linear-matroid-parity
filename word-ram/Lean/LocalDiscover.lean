import LocalMarks
/-! Bare line / child label updates and strict descent in a finite
neutral budget. The line convention is exactly ParityCode.pair. -/
namespace LocalDiscover
open Lean.Grind ParityBud ParityCode RebuildGeometry RebuildMove RebuildLive
  RebuildLimbs RebuildVirtual RebuildPartition RebuildStart RebuildChildren
  RebuildPrices LocalMarks

def Numbered (w : World) := ∀ e ∈ w.G, ∃ k, e = pair k

def other (i : Nat) := if i%2 = 0 then i+1 else i-1

def line (d : Scores) (i : Nat) : Scores :=
  ⟨fun x => if x = i then 1 else if x = other i then -1 else d.a x,d.σ⟩
def child (d : Scores) (k : Nat) (plus : Bool) : Scores :=
  ⟨d.a,fun j => if j = k then if plus then 1 else -1 else d.σ j⟩

def idle (a : Nat → Int) (i : Nat) := decide (a i = 0)
def budget (w : World) (H : Nat) (d : Scores) :=
  pop (idle d.a) (ends w.G) + pop (idle d.σ) (children w H)

variable {w : World} {H i j k : Nat} {d : Scores} {xs : List Nat}

theorem swap (i : Nat) : other i ≠ i ∧ other (other i) = i := by
  unfold other
  repeat' first | split | omega

theorem opposite (n : Numbered w) (hi : i ∈ ends w.G) :
    other i ∈ ends w.G ∧ ∀ k ∈ w.keys, w.S k (other i) = w.S k i := by
  obtain ⟨e,m,t⟩ := ParityTight.ends_iff.mp hi
  obtain ⟨r,rfl⟩ := n _ m
  have lhs : other (pair r).1 = (pair r).2 := by unfold other pair; simp
  have rhs : other (pair r).2 = (pair r).1 := by rw [←lhs,(swap _).2]
  rcases t with rfl|rfl
  · rw [lhs]
    exact ⟨ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩,fun _ h => (w.real _ h _ m).symm⟩
  rw [rhs]
  exact ⟨ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩,fun _ h => w.real _ h _ m⟩

theorem lineMarked (n : Numbered w) (l : Limbs w H (children w H))
    (s : Marked w H d) (hi : i ∈ ends w.G) (off : lookup w H i = none) :
    Marked w H (line d i) := by
  obtain ⟨m,same⟩ := opposite n hi
  have no (x) (hx : x ∈ ends w.G) (t) (ht : t ∈ w.keys) (z) (hz : slot w t z) : z ≠ x :=
    fun e => (List.nodup_append.mp w.labels).2.2 _ hx _ (slotEnd ht hz) e.symm
  refine ⟨⟨?_,?_,?_⟩,?_,s.node⟩
  · intro e he
    obtain ⟨r,rfl⟩ := n _ he
    have old := s.bare.line _ he
    simp only [line,pair] at old ⊢
    unfold other
    split <;> split <;> repeat' first | split | omega
  · intro t ht z hz
    simp [line,no _ hi _ ht _ hz,no _ m _ ht _ hz,s.bare.dummy _ ht _ hz]
  · intro k hk x hx ink
    have neg := (uncovered off _ hk).1
    have f : x ≠ i := fun e => neg (e ▸ ink)
    have g : x ≠ other i := fun e => neg ((same _ (l.known hk)).symm.trans (e ▸ ink))
    simp [line,f,g,s.bare.child _ hk _ hx ink]
  intro x
  have h := s.element x
  simp only [bounded,line] at h ⊢
  repeat' first | split | omega

theorem childMarked (s : Marked w H d) (k : Nat) (p : Bool) : Marked w H (child d k p) := by
  refine ⟨s.bare,s.element,?_⟩
  intro x
  have h := s.node x
  simp only [bounded,child] at h ⊢
  split
  · cases p <;> simp
  exact h

theorem lessPop {a b : Nat → Int} (subset : ∀ x, b x = 0 → a x = 0) (xs : List Nat) :
    pop (idle b) xs ≤ pop (idle a) xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [pop,pop]
    by_cases h : b x = 0
    · simp [idle,h,subset _ h] at ih ⊢
      exact ih
    simp only [idle,h,decide_false,Bool.toNat_false] at ih ⊢
    omega

theorem strictPop {a b : Nat → Int} (subset : ∀ x, b x = 0 → a x = 0)
    (m : i ∈ xs) (z : a i = 0) (nz : b i ≠ 0) :
    pop (idle b) xs < pop (idle a) xs := by
  have p := List.perm_cons_erase m
  rw [pop_perm _ p,pop_perm (idle a) p,pop,pop]
  have le := lessPop subset (xs.erase i)
  have u : idle a i = true := by simp [idle,z]
  have v : idle b i = false := by simp [idle,nz]
  rw [u,v,Bool.toNat_true,Bool.toNat_false]
  omega

theorem lineLess (hi : i ∈ ends w.G) (z : d.a i = 0) :
    budget w H (line d i) < budget w H d := by
  have sub : ∀ x, (line d i).a x = 0 → d.a x = 0 := by
    intro x
    simp only [line]
    split
    · simp
    split <;> simp
  have less := strictPop sub hi z (by simp [line])
  exact Nat.add_lt_add_right less _

theorem childLess (m : k ∈ children w H) (z : d.σ k = 0) (p : Bool) :
    budget w H (child d k p) < budget w H d := by
  have sub : ∀ x, (child d k p).σ x = 0 → d.σ x = 0 := by
    intro x
    cases p <;> simp [child] <;> grind
  have less := strictPop sub m z (by cases p <;> simp [child])
  exact Nat.add_lt_add_left less _

#print axioms swap
#print axioms opposite
#print axioms lineMarked
#print axioms childMarked
#print axioms lessPop
#print axioms strictPop
#print axioms lineLess
#print axioms childLess

end LocalDiscover
