import ParityNest

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Merging at two distinct outlets of a common unit. The common unit
supplies the first part of each code. The rest belongs to an open
chain whose two ends can have different heights.
-/
namespace ParityFork
open ParityChain ParityRoute ParityStitch ParityNest
variable {V L : Type} {ls : List L} {h : V → Int} {area : L → Prop}
  {d c e : V} {ports E : V → Prop}
variable (o : Outlet ls h area d ports)

include o in
theorem separate (y z : V) (hy : ports y) (hz : ports z) (eq : h y = h z) : y = z := by
  have u := o.sum y hy
  have v := o.sum z hz
  exact o.unique y z hy hz (fun i hi =>
    same_digit hi (o.size y hy) (o.size z hz) (by omega) (zero_shift ls i))

variable (u : Lineup ls h E)
structure Join (c e : V) : Prop where
  left : ports c
  right : ports e
  distinct : c ≠ e
  linkL : h c + h (a u) = 0
  linkR : h e + h (b u) = 0
  privateArea : ∀ i ∈ ls, area i → ¬union u i
  apart : ∀ y, E y → ¬ports y

variable [DecidableEq V] [DecidablePred E]
def anchor (u : Lineup ls h E) (c e y : V) :=
  if E y then (if (chain u).left y then c else e) else y
def rest (u : Lineup ls h E) (y : V) (i : L) :=
  if E y then digitsAt (chain u) y i else 0
def dig (o : Outlet ls h area d ports) (u : Lineup ls h E) (c e y : V) (i : L) :=
  o.dig (anchor u c e y) i + rest u y i

variable (j : Join (area:=area) (ports:=ports) u c e)
include j

theorem old (y : V) (hy : ports y ∨ E y) : ports (anchor u c e y) := by
  unfold anchor
  split
  · split
    · exact j.left
    · exact j.right
  · exact hy.resolve_right (by assumption)

theorem split_height (y : V) : h y = h (anchor u c e y) + code (rest u y) ls := by
  by_cases he : E y
  · have h₀ := height_from (chain u) (assemble _ (track u)) he
    have l := j.linkL
    have r := j.linkR
    have eq : rest u y = digitsAt (chain u) y := by funext i; simp [rest,he]
    rw [eq]
    change h y = (if (chain u).left y then -h (a u) else -h (b u)) +
      code (digitsAt (chain u) y) ls at h₀
    unfold anchor
    rw [if_pos he]
    split <;> split at h₀ <;> first | contradiction | omega
  · rw [code_zero _ _ (by simp [rest,he])]
    simp [anchor,he]

omit j in
theorem in_rest (y : V) (i : L) (hi : i ∈ ls) (hn : rest u y i ≠ 0) : union u i := by
  unfold rest at hn
  split at hn
  · exact contained u y (by assumption) i hi hn
  · contradiction

theorem in_center (y : V) (i : L) (hi : i ∈ ls) (ha : area i) :
    dig o u c e y i = o.dig (anchor u c e y) i := by
  have hz : rest u y i = 0 := Classical.byContradiction
    (fun hn => j.privateArea i hi ha (in_rest u y i hi hn))
  simp [dig,hz]

theorem recover_anchor (y z : V) (hy : ports y ∨ E y) (hz : ports z ∨ E z)
    (eq : ∀ i ∈ ls, dig o u c e y i = dig o u c e z i) :
    anchor u c e y = anchor u c e z := by
  apply o.unique _ _ (old u j y hy) (old u j z hz)
  intro i hi
  by_cases ha : area i
  · rw [← in_center o u j y i hi ha,← in_center o u j z i hi ha,eq i hi]
  · have zero : ∀ v, ports v → o.dig v i = 0 :=
      fun v hv => Classical.byContradiction (fun hn => ha (o.support v hv i hi hn))
    rw [zero _ (old u j y hy),zero _ (old u j z hz)]

theorem recover_port (y z : V) (hy : ports y ∨ E y) (hz : ports z ∨ E z)
    (eq : ∀ i ∈ ls, dig o u c e y i = dig o u c e z i) : y = z := by
  have a₀ := recover_anchor o u j y z hy hz eq
  have r : ∀ i ∈ ls, rest u y i = rest u z i := by
    intro i hi
    have t := eq i hi
    rw [dig,dig,a₀] at t
    omega
  by_cases ey : E y
  · have ez : E z := by
      apply Classical.byContradiction; intro ne
      obtain ⟨i,hi,hn⟩ := occupied u y ey
      exact hn (by simpa [rest,ey,ne] using r i hi)
    apply parallel (chain u) ey ez
    · intro i hi
      simpa only [rest,if_pos ey,if_pos ez] using r i hi
    · simp only [anchor,if_pos ey,if_pos ez] at a₀
      have := j.distinct
      grind
  · by_cases ez : E z
    · obtain ⟨i,hi,hn⟩ := occupied u z ez
      exact False.elim (hn (by simpa [rest,ey,ez] using (r i hi).symm))
    · simpa [anchor,ey,ez] using a₀

def merge [DecidableEq L] (join : Join (area:=area) (ports:=ports) u c e) (h' : V → Int) (d' : V)
    (free : ¬ (ports d' ∨ E d')) (bud : h' d' = h d)
    (stay : ∀ y, ports y ∨ E y → h' y = h y) :
    Outlet ls h' (fun i => area i ∨ union u i) d' (fun y => ports y ∨ E y) where
  dig := fun y i => if i ∈ ls then dig o u c e y i else 0
  free := free
  size := by
    intro y hy i
    dsimp only
    split
    · rename_i hi
      have p := old u join y hy
      by_cases ha : area i
      · rw [in_center o u join y i hi ha]; exact o.size _ p i
      · have hz : o.dig (anchor u c e y) i = 0 := Classical.byContradiction
          (fun hn => ha (o.support _ p i hi hn))
        rw [dig,hz,Int.zero_add,rest]
        split
        · exact small_at (chain u) (by assumption) i
        · omega
    · omega
  nonzero := by
    intro y hy
    have p := old u join y hy
    obtain ⟨i,hi,hn⟩ := o.nonzero _ p
    exact ⟨i,hi,by rw [if_pos hi,in_center o u join y i hi (o.support _ p i hi hn)]; exact hn⟩
  support := by
    intro y hy i hi hn
    rw [if_pos hi,dig] at hn
    by_cases t : rest u y i = 0
    · rw [t,Int.add_zero] at hn
      exact .inl (o.support _ (old u join y hy) i hi hn)
    · exact .inr (in_rest u y i hi t)
  sum := by
    intro y hy
    rw [bud,stay y hy,split_height u join y,←Int.add_assoc,o.sum _ (old u join y hy)]
    exact (code_add _ _ _ _ (by intro i hi; rw [if_pos hi]; rfl)).symm
  unique := by
    intro y z hy hz eq
    exact recover_port o u join y z hy hz (fun i hi => by simpa only [if_pos hi] using eq i hi)

#print axioms separate
#print axioms old
#print axioms split_height
#print axioms in_rest
#print axioms in_center
#print axioms recover_anchor
#print axioms recover_port
end ParityFork
