import PortPivotSwap

/-! The actual sheared initial chart and its conserved endpoint prices, including all dark launch mates. Every point through the computed event time satisfies the full v0.3 Valid predicate. -/
set_option linter.deprecated false

namespace PortPivot
open PortEvent
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F]
variable {u : Input F P} {x y z : Ctrl F P} {i j : Nat}


open ParityInit

def stage (u : Input F P) : Table Nat F :=
  ⟨roots u, nonbasis u, ParityPeelMixed.pad (roots u) (nonbasis u)
    (fun k l => normalized u ((k-(u.n+u.m))/2) l)⟩

theorem stage_panel (h : (stage u).M i j ≠ 0) : i ∈ roots u ∧ j ∈ nonbasis u :=
  Classical.byContradiction (fun n => h (if_neg n))

theorem stage_at (hi : i < u.m) (hj : j ∈ nonbasis u) :
    (stage u).M (root u i) j = normalized u i j := by
  have h : root u i ∈ roots u := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [stage]; dsimp
  rw [ParityPeelMixed.pad,if_pos ⟨h,hj⟩,show (root u i-(u.n+u.m))/2=i by unfold root;omega]

theorem stage_low (even : u.m%2=0) (hi : i < u.m) (hj : j ∈ nonbasis u)
    (nz : (stage u).M (root u i) j ≠ 0) : j/2 < count u := by
  rw [stage_at hi hj] at nz
  rw [nonbasis,ordinaryLabels _ even] at hj
  rcases List.mem_append.mp hj with h|h
  · have := List.mem_range.mp h
    have := bounds even
    omega
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact False.elim (nz (norm_passive even i a))

theorem stage_eq (even : u.m%2=0) (hi : i ∈ u.rows) (b : Nat → F) :
    mv (normalized u) (roots u) b i = b (root u i) := by
  have h : root u i ∈ roots u := List.mem_map.mpr ⟨_,hi,rfl⟩
  refine Eq.trans ?_ (ParityCheck.pick (roots u) b _ h (distinct u))
  apply congr_lin
  intro k hk
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hk
  rw [norm_root even]
  unfold root
  split <;> split <;> first | rfl | omega

theorem stage_basis (even : u.m%2=0) : Basis (normalized u) u.rows (roots u) := by
  refine ⟨by simp [roots,Input.rows],distinct _,?_⟩
  intro b rel k hk
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
  exact (stage_eq even ha b).symm.trans (rel a ha)

theorem stage_rep (even : u.m%2=0) :
    Represents (normalized u) u.rows (roots u) (nonbasis u) [] [] (stage u).M (fun _ _ => 0) := by
  refine ⟨?_,?_,?_⟩
  · intro _ _ _ no; contradiction
  · intro _ no; contradiction
  · intro i hi j hj
    rw [stage_eq even hi]
    change (stage u).M (root u i) j - 0 = _
    rw [stage_at (List.mem_range.mp hi) hj]
    grind

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P} {t : Lex P} {d : Bid}

def atPrice (u : Input F P) (x : Ctrl F P) (t : Lex P) (k : Nat) :=
  let j := k/2
  if j < count u then
    if k = lead u j then leadCost u x t j else trailCost u x t j
  else if k%2=0 then pairPrice x j + t else pairPrice x j - t

theorem atLead (hj : j < count u) (x : Ctrl F P) (t : Lex P) :
    atPrice u x t (lead u j) = leadCost u x t j := by
  simp only [atPrice,(idx_le u j).1,if_pos hj,if_true]

theorem atTrail (hj : j < count u) (x : Ctrl F P) (t : Lex P) :
    atPrice u x t (trail u j) = trailCost u x t j := by
  simp only [atPrice,(idx_le u j).2,if_pos hj,if_neg (Ne.symm (order_ne u j))]

theorem atRoot (even : u.m%2=0) (x : Ctrl F P) (t : Lex P) (i : Nat) :
    atPrice u x t (root u i) = rootCost u x t i := by
  rw [launchIndex u even]
  simp only [atPrice,show 2*(count u+i)/2=count u+i by omega,if_neg (show ¬count u+i<count u by omega),
    if_pos (show 2*(count u+i)%2=0 by omega),rootCost]

theorem conserved (even : u.m%2=0) (p : Written sc u x (grand u)) (t : Lex P)
    (e : Nat × Nat) (he : e ∈ ordinary u ++ units u) :
    atPrice u x t e.1 + atPrice u x t e.2 = tagged sc u e := by
  obtain ⟨j,rfl⟩ := aligned even e he
  have h := ParityNo.fst_mem_ends _ _ he
  rw [fullLabels u even] at h
  have h' : 2*j < span u := List.mem_range.mp h
  have eq : pairPrice x j + pairPrice x j = tagged sc u (pair j) := by
    have e := valueOf sc p even h'
    change pairPrice x (2*j/2) = _ at e
    rw [show 2*j/2 = j by omega] at e
    rw [e,ParityDecode.cost,show 2*j/2=j by omega,ParityPrice.halves]
  change atPrice u x t (2*j) + atPrice u x t (2*j+1) = _
  rw [←eq]
  by_cases hj : j < count u
  · have a := atLead hj x t
    have b := atTrail hj x t
    have c := balance u x t j
    rcases order u j with ⟨f,g⟩|⟨f,g⟩ <;> rw [f] at a <;> rw [g] at b <;> grind
  · simp only [atPrice,show 2*j/2=j by omega,show (2*j+1)/2=j by omega,if_neg hj,
      if_pos (show 2*j%2=0 by omega),if_neg (show ¬(2*j+1)%2=0 by omega)]
    grind

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem stage_valid (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0)
    (ht : t ≤ clock sc u x d) :
    Valid (normalized u) u.rows (ends (ordinary u ++ units u)) (atPrice u x t) (stage u) := by
  refine ⟨?_,stage_basis even,stage_rep even,fun _ _ => stage_panel,?_⟩
  · rw [fullLabels u even]
    exact (layout u even).symm
  · intro k l nz
    obtain ⟨rk,nl⟩ := stage_panel nz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rk
    have im := List.mem_range.mp hi
    have hj := stage_low even im nl nz
    rw [stage_at im nl] at nz
    rw [atRoot even]
    have a := order u (l/2)
    by_cases e : l = lead u (l/2)
    · rw [e] at nz ⊢
      rw [atLead hj]
      exact (lead_safe p even hj im _ nz).1
    · have f : l = trail u (l/2) := by omega
      rw [f] at nz ⊢
      rw [atTrail hj]
      exact (trail_safe win p even hj im ht nz).1

end PortPivot

