import PortLoadedGoal
import ParityPriceDigits

/-!
Exact lexicographic prices on input pairs, penalty pairs and all launch pairs.
A read of the two consecutive value cells for a pair is its endpoint price.
The tag proof uses addition in the given price group only.
-/
namespace PortController
open Lean.Grind ParityCode ParityMachine ParityRectRun
open SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex tag)
open ParityPriceDigits (count)

variable {F P : Type}
def grand (u : Input F P) := count u + u.m
def slot (i : Nat) := 16 + 2*i

theorem launchIndex (u : Input F P) (even : u.m%2=0) (i : Nat) :
    root u i = 2*(count u+i) := by
  unfold root count Input.n
  omega

theorem memberInput (u : Input F P) {i : Nat} (hi : i < u.g) :
    pair i ∈ u.G := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem memberExtra (u : Input F P) {i : Nat} (h₁ : ¬ i < u.g) (h₂ : i < count u) :
    pair i ∈ extra u := by
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range'.mpr ⟨i-u.g,?_,?_⟩,rfl⟩
  · unfold count at h₂; omega
  · omega

theorem memberLaunch (u : Input F P) (even : u.m%2=0) {i : Nat}
    (h₁ : ¬ i < count u) (h₂ : i < grand u) : pair i ∈ units u := by
  apply List.mem_map.mpr
  refine ⟨i-count u,List.mem_range.mpr ?_,?_⟩
  · unfold grand at h₂; omega
  · rw [launchIndex u even,show count u + (i-count u) = i by omega]
    rfl

theorem totalColumns (u : Input F P) (even : u.m%2=0) : 2 * grand u = span u := by
  unfold grand span count Input.n
  omega

theorem fullLabels (u : Input F P) (even : u.m%2=0) :
    ends (ordinary u ++ units u) = List.range (span u) := by
  rw [ends_append,ordinaryLabels _ even,units,rootsLabels,List.range_eq_range',List.range_eq_range']
  have g := List.range'_append_1 (s:=0) (m:=u.n+u.m) (n:=2*u.m)
  rw [Nat.zero_add] at g
  rw [g,show u.n+u.m+2*u.m = span u by unfold span; omega]

variable [IntModule P] [LE P] (sc : Scalars P)
def twice (x : P) := x+x
def times32 (x : P) := twice (twice (twice (twice (twice x))))
theorem nextTag (i : Nat) : times32 (tag sc i) = tag sc (i+1) := by
  have power (x : P) : times32 x = (32 : Int) • x := by
    unfold times32 twice
    grind
  rw [power, tag, tag, Int.pow_succ, Int.mul_comm, IntModule.mul_zsmul]

variable [DecidableLE P]
def quote (u : Input F P) (i : Nat) :=
  if i < u.g then u.weight i else if i < count u then penalty u sc
  else -(height u sc + height u sc)

def tagged (u : Input F P) (e : Nat × Nat) : Lex P := ⟨fullCost u sc e,tag sc (e.1/2)⟩
def stored (x : Ctrl F P) (j : Nat) : Lex P :=
  ⟨x.value (slot (j/2)),x.value (slot (j/2)+1)⟩
def Written (u : Input F P) (x : Ctrl F P) (i : Nat) :=
  ∀ j < i, x.value (slot j) = sc.half (quote sc u j) ∧
    x.value (slot j + 1) = sc.half (tag sc j)

theorem quote_eq (u : Input F P) (even : u.m%2=0) {i : Nat} (hi : i < grand u) :
    quote sc u i = fullCost u sc (pair i) := by
  unfold quote fullCost SinglePortStart.cost ParityPenalty.extend
  by_cases small : i < u.g
  · have hg := memberInput u small
    rw [ite_eq_left small,ite_eq_right (apart u even _ (List.mem_append_left _ hg)),
      ite_eq_right (disjoint u _ hg)]
    simp [Input.w,pair]
  · rw [ite_eq_right small]
    by_cases med : i < count u
    · have hu := memberExtra u small med
      rw [ite_eq_left med,ite_eq_right (apart u even _ (List.mem_append_right _ hu)),ite_eq_left hu]
    · rw [ite_eq_right med,ite_eq_left (memberLaunch u even med hi)]

theorem valueOf {u : Input F P} {x : Ctrl F P} (h : Written sc u x (grand u))
    (even : u.m%2=0) {j : Nat} (hj : j < span u) :
    stored x j = ParityDecode.cost (tagged sc u) (ParityPrice.half sc) j := by
  have n := totalColumns u even
  have l : j/2 < grand u := by omega
  obtain ⟨a,b⟩ := h _ l
  simp [stored,a,b,ParityDecode.cost,tagged,ParityPrice.half,quote_eq sc u even l,pair]

variable [Field F]

/-- Masked logical view: inactive names are never queried as active axes. -/
def table (u : Input F P) (x : Ctrl F P) : ParityInit.Table Nat F :=
  ⟨roots u, nonbasis u, ParityPeelMixed.pad (roots u) (nonbasis u) (reindex u x.field)⟩

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem valid {u : Input F P} {x : Ctrl F P} (h : Loaded sc u x) (even : u.m%2=0)
    (w : Written sc u x (grand u)) :
    ParityInit.Valid (augmented u) u.rows (ends (ordinary u ++ units u)) (stored x) (table u x) := by
  have support (i j : Nat) (nz : (table u x).M i j ≠ 0) : i ∈ roots u ∧ j ∈ nonbasis u := by
    by_cases yes : i ∈ roots u ∧ j ∈ nonbasis u
    · exact yes
    · exact (nz (ite_eq_right yes)).elim
  refine ⟨?_,h.basis,?_,support,?_⟩
  · rw [fullLabels u even]
    exact h.partition.symm
  · apply ParityInsert.replace h.represented
    intro i hi j hj
    simp only [List.append_nil] at hi hj
    exact ite_eq_left ⟨hi,hj⟩
  · intro i j nz
    obtain ⟨hi,hj⟩ := support i j nz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    have hm := List.mem_range.mp ha
    have pos : root u a < span u := by unfold root span; omega
    have nj := (names u even j hj).1
    have low : j < u.n+u.m := by
      apply Classical.byContradiction
      intro ge
      have z : matrix u a j = 0 := by
        rw [matrix,ite_eq_left hm,ite_eq_right (by omega),ite_eq_right (by omega)]
      have e := h.data.done hm nj
      have hi' : root u a ∈ roots u := List.mem_map.mpr ⟨a,ha,rfl⟩
      apply nz
      change ParityPeelMixed.pad (roots u) (nonbasis u) (reindex u x.field) (root u a) j = 0
      rw [ParityPeelMixed.pad,ite_eq_left ⟨hi',hj⟩,reindex,
        show (root u a - (u.n+u.m))/2 = a by unfold root; omega,e,z]
    have be : pair (j/2) ∈ ordinary u := by
      change pair (j/2) ∈ ParityCollision.lines u
      rw [ParityPriceDigits.listed]
      apply List.mem_map.mpr
      refine ⟨_,List.mem_range.mpr ?_,rfl⟩
      unfold count
      unfold Input.n at low
      omega
    have la : pair (root u a/2) ∈ units u := by
      rw [launchIndex u even, show 2*(count u+a)/2 = count u+a by omega]
      exact memberLaunch u even (by omega) (by unfold grand; omega)
    have lt := lower u sc even la be
    rw [valueOf sc w even pos,valueOf sc w even nj]
    have ha' := sc.halves (fullCost u sc (pair (root u a/2)))
    have hb' := sc.halves (fullCost u sc (pair (j/2)))
    rw [ParityPrice.compare]
    change sc.half (fullCost u sc (pair (root u a/2))) ≤ sc.half (fullCost u sc (pair (j/2))) ∧
      (sc.half (fullCost u sc (pair (j/2))) ≤ sc.half (fullCost u sc (pair (root u a/2))) → _)
    constructor
    · grind
    · intro bad
      exact False.elim (by grind)

#print axioms nextTag
#print axioms valueOf
#print axioms valid
end PortController

