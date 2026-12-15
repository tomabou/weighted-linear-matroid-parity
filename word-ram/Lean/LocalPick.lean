import LocalDiscover
/-! Executable priority: read any positive-positive collision before
touching an idle unit. Every returned edge is oriented by its sender. -/
namespace LocalPick
open Lean.Grind ParityBud RebuildGeometry RebuildMove RebuildLive RebuildLimbs
  RebuildChildren RebuildPrices RebuildGateGeometry RebuildScan RebuildSelect
  RebuildSlack LocalMarks

variable {F P : Type} [Field F] [IntModule P] [DecidableEq F] [DecidableEq P]

def tie (s : State F P) (x y : Nat) :=
  Touch s.M x y ∧ sep s.w.S s.p.q s.cs x y = s.p.a x + s.p.a y

def test (s : State F P) (x y : Nat) :=
  decide (s.M x y ≠ 0 ∨ s.M y x ≠ 0) &&
    decide (sep s.w.S s.p.q s.cs x y = s.p.a x + s.p.a y)

def priority (s : State F P) (H : Nat) (d : Scores) (e : Entry) :=
  offending s H d.a d.σ e && decide (sign s.w H d e.1 = 1 ∧ sign s.w H d e.2 = 1)

def collision (s : State F P) (H : Nat) (d : Scores) :=
  (pool s.w).find? (priority s H d)

def read (s : State F P) (H : Nat) (d : Scores) :=
  match collision s H d with
  | some e => some e
  | none => hit s H d.a d.σ

def orient (w : World) (H : Nat) (d : Scores) (e : Entry) :=
  if sign w H d e.1 = 1 then e else (e.2,e.1)

def pick (s : State F P) (H : Nat) (d : Scores) :=
  (read s H d).map (orient s.w H d)

structure Reached (s : State F P) (H : Nat) (d : Scores) (r y : Nat) : Prop where
  sender : sign s.w H d r = 1
  receive : sign s.w H d y = 0 ∨ sign s.w H d y = 1
  ir : s.w.S H r = true
  iy : s.w.S H y = true
  edge : tie s r y
  diff : ¬sameChild s.w (children s.w H) r y

variable {s : State F P} {i j H r y : Nat} {d : Scores}

theorem tested : test s i j = true ↔ tie s i j := by
  simp only [test,tie,Touch,Bool.and_eq_true,decide_eq_true_eq]

omit [DecidableEq F] [DecidableEq P] in
theorem reverse (e : tie s i j) : tie s j i := by
  refine ⟨e.1.symm,?_⟩
  rw [ParityTight.sep_symm,AddCommMonoid.add_comm (s.p.a j),e.2]

theorem report (m : read s H d = some (i,j)) : Conflict s H d.a d.σ i j := by
  unfold read at m
  cases e : collision s H d with
  | none => rw [e] at m; exact conflict m
  | some p =>
    rw [e] at m
    cases m
    have yes := List.find?_some e
    exact offense.mp (Bool.and_eq_true_iff.mp yes).1

theorem quiet (m : pick s H d = none) : hit s H d.a d.σ = none := by
  have z : read s H d = none := by simpa [pick] using m
  unfold read at z
  split at z
  · contradiction
  exact z

variable [LE P]

omit [DecidableEq F] [DecidableEq P] in
theorem inPanel (v : Feasible s.w s.cs s.M s.p) (e : tie s i j) :
    i ∈ s.w.panel ∧ j ∈ s.w.panel :=
  e.1.elim (fun m => v.support _ _ m) (fun m => (v.support _ _ m).symm)

theorem found (v : Feasible s.w s.cs s.M s.p) (l : Limbs s.w H (children s.w H))
    (a : Marked s.w H d) (m : pick s H d = some (r,y)) : Reached s H d r y := by
  unfold pick at m
  cases z : read s H d with
  | none => simp [z] at m
  | some p =>
    rcases p with ⟨i,j⟩
    obtain ⟨nz,x,b,eq,diff,pos⟩ := report z
    have edge : tie s i j := ⟨.inl nz,eq⟩
    obtain ⟨hi,hj⟩ := v.support i j nz
    have left := signBound l a hi x
    have right := signBound l a hj b
    change 0 < sign s.w H d i + sign s.w H d j at pos
    unfold bounded at left right
    simp only [z,Option.map_some,orient] at m
    split at m
    · rename_i plus
      cases m
      exact ⟨plus,by omega,x,b,edge,diff⟩
    cases m
    refine ⟨by omega,by omega,b,x,reverse edge,?_⟩
    rintro ⟨k,h,u,t⟩
    exact diff ⟨k,h,t,u⟩

omit [LE P] in
theorem noEarlier (m : pick s H d = some (r,y)) (idle : sign s.w H d y = 0) :
    collision s H d = none := by
  cases e : collision s H d with
  | none => rfl
  | some p =>
    have yes := List.find?_some e
    have pp := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp yes).2
    rcases p with ⟨i,j⟩
    simp only [pick,read,e,Option.map_some,orient,ite_eq_left pp.1] at m
    cases m
    have plus : sign s.w H d y = 1 := pp.2
    omega

#print axioms tested
#print axioms reverse
#print axioms report
#print axioms quiet
#print axioms inPanel
#print axioms found
#print axioms noEarlier

end LocalPick
