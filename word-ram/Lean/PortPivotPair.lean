import PortPivotChart

/-! The two actual pivots. The first pivot leaves the follower entry exactly unchanged, since the normalized follower is zero at the first row. -/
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
variable {d : Bid}

def phase1 (u : Input F P) (d : Bid) :=
  pivot (stage u) (root u d.top) (lead u d.line)

def phase2 (u : Input F P) (d : Bid) :=
  pivot (phase1 u d) (root u d.mate) (trail u d.line)

def residual (u : Input F P) (d : Bid) :=
  ((roots u).erase (root u d.top)).erase (root u d.mate)

theorem low_labels (even : u.m%2=0) (hj : j < count u) :
    lead u j < u.n+u.m ∧ trail u j < u.n+u.m := by
  have := order u j
  have := bounds even
  omega

theorem low_names (even : u.m%2=0) (hj : j < count u) :
    lead u j ∈ nonbasis u ∧ trail u j ∈ nonbasis u := by
  obtain ⟨h,k⟩ := low_labels even hj
  rw [nonbasis,ordinaryLabels _ even]
  exact ⟨List.mem_append_left _ (List.mem_range.mpr h), List.mem_append_left _ (List.mem_range.mpr k)⟩

omit [Field F] [DecidableEq F] in
theorem root_mem (hi : i < u.m) : root u i ∈ roots u :=
  List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩

theorem target_B (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (phase2 u d).B = trail u d.line :: lead u d.line :: residual u d := by
  have lt := (low_labels even o.line).1
  have ne : lead u d.line ≠ root u d.mate := by unfold root;omega
  change _ :: (lead u d.line :: (roots u).erase (root u d.top)).erase (root u d.mate) = _
  rw [List.erase_cons_tail (by simpa using ne)]; rfl

theorem first_nz (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (stage u).M (root u d.top) (lead u d.line) ≠ 0 := by
  rw [stage_at o.row (low_names even o.line).1]
  exact lead_top even o.line o.top

theorem second_cell (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (phase1 u d).M (root u d.mate) (trail u d.line) = W u d.line d.mate := by
  have lt := (low_labels even o.line).1
  have lt' := (low_labels even o.line).2
  have nd : root u d.mate ≠ root u d.top := by have := o.down;unfold root;omega
  have ne : root u d.mate ≠ lead u d.line := by unfold root;omega
  have nb : root u d.mate ∈ (phase1 u d).B :=
    List.mem_cons_of_mem _ ((List.mem_erase_of_ne nd).mpr (root_mem o.col))
  have nc : trail u d.line ∈ (phase1 u d).N :=
    List.mem_cons_of_mem _ ((List.mem_erase_of_ne (Ne.symm (order_ne u d.line))).mpr
      (low_names even o.line).2)
  have away : trail u d.line ≠ root u d.top := by unfold root;omega
  have z : (stage u).M (root u d.top) (trail u d.line) = 0 :=
    (stage_at o.row (low_names even o.line).2).trans (same_sender even o.line o.top)
  unfold phase1 at nb nc ⊢
  rw [pivot_at nb nc,exchange,if_neg ne,ratio,prior,if_neg away,prior,if_neg away,z,
    Field.div_eq_mul_inv,stage_at o.col (low_names even o.line).2,W]
  grind

theorem second_nz (even : u.m%2=0) (o : Offer u d.line d.top d.mate) :
    (phase1 u d).M (root u d.mate) (trail u d.line) ≠ 0 := by
  rw [second_cell even o]
  exact o.trail_live even

variable [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem phase1_valid (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0) :
    Valid (normalized u) u.rows (ends (ordinary u ++ units u))
      (atPrice u x (clock sc u x d)) (phase1 u d) := by
  have start := stage_valid win p even (Std.le_refl _)
  have nd : (ends (ordinary u ++ units u)).Nodup := by rw [fullLabels u even];exact List.nodup_range
  refine valid_pivot start nd (first_nz even win.offer) ?_
  rw [atRoot even,atLead win.offer.line]
  exact (win.tight p).2.1

theorem phase2_valid (win : Winner u x d) (p : Written sc u x (grand u)) (even : u.m%2=0) :
    Valid (normalized u) u.rows (ends (ordinary u ++ units u))
      (atPrice u x (clock sc u x d)) (phase2 u d) := by
  have start := phase1_valid win p even
  have nd : (ends (ordinary u ++ units u)).Nodup := by rw [fullLabels u even];exact List.nodup_range
  refine valid_pivot start nd (second_nz even win.offer) ?_
  rw [atRoot even,atTrail win.offer.line]
  exact (win.tight p).2.2

end PortPivot

