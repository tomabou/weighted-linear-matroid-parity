import ParityFinish
import ParityCode
import ParityProgress

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
Use an actual extension of the input rather than assuming that the
function representing the original matrix magically has identity entries
outside its given rectangular domain.
-/
namespace ParityPad
open Lean.Grind ParityCode ParityLayout ParityBridge ParityBud ParitySolver ParityPenalty
  ParityEnumerate ParityFinish

variable {F P : Type} (u : Input F P)
def extra : Pairs Nat := (List.range' u.g (u.m/2)).map pair

theorem labels (a k : Nat) : ends ((List.range' a k).map pair) = List.range' (2*a) (2*k) := by
  induction k generalizing a with
  | zero => simp [ends]
  | succ k ih =>
    rw [List.range'_succ,List.map_cons]
    change 2*a :: (2*a+1) :: ends ((List.range' (a+1) k).map pair) = _
    rw [ih,Nat.mul_succ,Nat.mul_succ,List.range'_succ,List.range'_succ]

theorem given : ends u.G = List.range u.n := by
  rw [Input.G,List.range_eq_range',labels,Input.n,List.range_eq_range']

theorem auxiliary (even : u.m % 2 = 0) : ends (extra u) = List.range' u.n u.m := by
  rw [extra,labels,show 2*(u.m/2) = u.m by omega]; rfl

theorem nd : (ends (u.G ++ extra u)).Nodup := by
  rw [ends_append,given,List.range_eq_range',extra,labels,Input.n]
  have h := List.range'_append_1 (s:=0) (m:=2*u.g) (n:=2*(u.m/2))
  simp only [Nat.zero_add] at h ⊢
  rw [h]
  exact List.nodup_range' 1

theorem disjoint : ∀ e ∈ u.G, e ∉ extra u := by
  intro e he hn
  have h := nd u
  rw [ends_append] at h
  exact (List.nodup_append.mp h).2.2 _ (ParityNo.fst_mem_ends _ _ he) _
    (ParityNo.fst_mem_ends _ _ hn) rfl

variable [Field F]
def matrix (i j : Nat) : F :=
  if i < u.m then
    if j < u.n then u.a i j else if i+u.n = j then 1 else 0
  else 0

theorem padded (even : u.m % 2 = 0) : Basis (matrix u) u.rows (ends (extra u)) := by
  apply ParityNo.identity_basis
  · simp only [extra,Input.rows,List.length_map,List.length_range',List.length_range]; omega
  · rw [auxiliary u even]; exact List.nodup_range' 1
  · rw [auxiliary u even]
    intro x hx
    obtain ⟨i,hi,hx⟩ := List.mem_range'.mp hx
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    intro y hy
    obtain ⟨j,_,hy⟩ := List.mem_range'.mp hy
    rw [matrix,if_pos hi,if_neg (by omega : ¬y < u.n),show i+u.n=x by omega]

theorem restrict {X : List Nat} (inc : X ⊆ ends u.G) :
    Basis (matrix u) u.rows X ↔ Basis u.a u.rows X := by
  have eq (b : Nat → F) (i : Nat) (hi : i ∈ u.rows) :
      mv (matrix u) X b i = mv u.a X b i := by
    apply congr_lin
    intro j hj
    have hj' := inc hj
    rw [given] at hj'
    rw [matrix,if_pos (List.mem_range.mp hi),if_pos (List.mem_range.mp hj')]
  unfold Basis independent
  constructor
  · rintro ⟨k,nd',h⟩
    exact ⟨k,nd',fun v hv => h v (fun i hi => (eq v i hi).trans (hv i hi))⟩
  · rintro ⟨k,nd',h⟩
    exact ⟨k,nd',fun v hv => h v (fun i hi => (eq v i hi).symm.trans (hv i hi))⟩

variable [IntModule P] [LE P]

theorem original {ans : Answer} (ok : Correct (matrix u) u.rows u.G u.w ans) :
    u.right ans := by
  cases ans with
  | none =>
    exact fun use he => ok use ((restrict u (ends_sub List.filter_sublist).subset).mpr he)
  | some b =>
    obtain ⟨⟨rest,part⟩,h,opt⟩ := ok
    have sub : ends b ⊆ ends u.G := by
      intro x hx
      apply (ends_perm part).symm.subset
      rw [ends_append]
      exact List.mem_append_left _ hx
    exact ⟨⟨rest,part⟩,(restrict u sub).mp h,fun use alt =>
      opt use ((restrict u (ends_sub List.filter_sublist).subset).mpr alt)⟩

variable [DecidableLE P] (sc : Scalars P)
def penalty := radius u.G u.w + radius u.G u.w + sc.unitW

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
omit [Field F] in
theorem high : radius u.G u.w + radius u.G u.w < penalty u sc := by
  have := sc.positive
  unfold penalty
  grind

variable [DecidableEq F] [DecidableEq P]
def Approved (ans : Answer) :=
  ∃ z : Candidate Nat F P Nat, validate (matrix u) u.rows u.G u.w z = some ans

theorem sound {ans : Answer} (h : Approved u ans) : u.right ans := by
  obtain ⟨z,hz⟩ := h
  exact original u (checked _ _ _ _ z hz)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem odd (ho : u.m % 2 = 1) : Approved u none := by
  exact ⟨.odd, by simp [validate,Input.rows,ho]⟩

theorem ready {c : Candidate Nat F P Nat} {B : List Nat} {k : Nat}
    (start : Basis (matrix u) u.rows B)
    (done : Ready (matrix u) u.rows u.G (extra u) u.w (penalty u sc) B k c) :
    ∃ ans, validate (matrix u) u.rows u.G u.w c = some ans ∧ Approved u ans ∧ u.right ans := by
  have h := (facts (disjoint u) (high u sc) (nd u) start done).1
  cases eq : validate (matrix u) u.rows u.G u.w c with
  | none => simp [eq] at h
  | some ans => exact ⟨ans,rfl,⟨c,eq⟩,sound u ⟨c,eq⟩⟩

#print axioms labels
#print axioms given
#print axioms auxiliary
#print axioms nd
#print axioms disjoint
#print axioms padded
#print axioms restrict
#print axioms original
#print axioms high
#print axioms sound
#print axioms odd
#print axioms ready
end ParityPad
