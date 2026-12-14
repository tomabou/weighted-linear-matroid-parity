import RebuildScan
/-! At the very first read of a local parent, the all-zero labels
except for the root tip force a concrete outgoing tight edge. No
extra cut size invariant or presupposed local forest is used. -/
namespace RebuildStart
open Lean.Grind ParityBud ParityCode ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildLimbs RebuildVirtual RebuildSlack RebuildForced
  RebuildPartition RebuildSelect RebuildHistory RebuildEvent RebuildChildren RebuildScan

def blank : Nat → Int := fun _ => 0

theorem bare (w : World) (ks : List Nat) : Bare w ks blank :=
  ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem zeroMark (p : Prices Int) (k i : Nat) : mark p k i 0 = p := by
  cases p with
  | mk a q =>
    have z (f : Nat → Int) (x : Nat) : bump f x 0 = f := by
      funext i; simp [bump]
    simp [mark,z]

theorem zeroKids (w : World) (ks : List Nat) (p : Prices Int) : kids w blank ks p = p := by
  induction ks with
  | nil => rfl
  | cons _ _ ih =>
    rw [kids,show blank _ = 0 from rfl,zeroMark,ih]

theorem zeroRole (w : World) (H : Nat) (ks : List Nat) (i : Nat) :
    role w H ks blank blank i = if i = tip w H then 1 else 0 := by
  have z : depth w blank ks i = 0 := by
    apply zeroPrice
    intro _ _; simp [blank]
  rw [role,z,trial,zeroKids]
  by_cases t : i = tip w H <;> simp [mark,bump,blank,t]

variable {P F : Type} [IntModule P] [LE P] [Field F] [DecidableEq F] [DecidableEq P]
  {s : State F P} {H v i j : Nat}

omit [IntModule P] [Field F] [LE P] [DecidableEq P] [DecidableEq F] in
theorem rootNoChild (lam : Laminar s.w.S s.w.keys) (hh : H ∈ s.w.keys)
    (t : i = tip s.w H ∨ j = tip s.w H) : ¬sameChild s.w (children s.w H) i j := by
  rintro ⟨k,hk,x,y⟩
  obtain ⟨m,neq,low⟩ := (lower lam hh).mp ((child_iff lam hh).mp hk).1
  have no := ancestorNot hh m neq.symm low (tipSlot _ _)
  rcases t with rfl|rfl
  · exact Bool.false_ne_true (no.symm.trans x)
  exact Bool.false_ne_true (no.symm.trans y)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

omit [DecidableEq F] [DecidableEq P] in
theorem witnessedEdge (valid : Feasible s.w s.cs s.M s.p)
    (lam : Laminar s.w.S s.w.keys) (f : Waiting s H v) :
    ∃ i j, Conflict s H blank blank i j := by
  obtain ⟨X,Y,live⟩ := f
  let fp := live.1.foot
  have t := (fp.stored _ fp.parent _ (tipSlot s.w H)).mpr (sides fp.parent).1
  obtain ⟨es,perm,orient,nz⟩ := ParityShieldDet.choose live.1.det
  have bal : price s.p.a (X++Y) = ParityShieldTerm.floorCost s.w.S s.p.q s.cs (X++Y) := by
    have g := live.1.gap
    unfold RebuildMove.cost ParityProgressShape.gap at g
    grind
  obtain ⟨tight,_⟩ := ParityShieldTerm.saturated valid.nonneg bal perm
    (fun e he => valid.dual _ _ (nz e he))
  obtain ⟨e,he,tipMem⟩ := ParityTight.ends_iff.mp (perm.mem_iff.mpr t)
  obtain ⟨x,y⟩ := orient _ he
  have one : e.1 = tip s.w H ∨ e.2 = tip s.w H := tipMem.imp Eq.symm Eq.symm
  refine ⟨e.1,e.2,nz _ he,fp.inside _ (List.mem_cons_of_mem _ (List.mem_append_left _ x)),
    fp.inside _ (List.mem_cons_of_mem _ (List.mem_append_right _ y)),
    tight _ he,rootNoChild lam fp.parent one,?_⟩
  rw [zeroRole,zeroRole]
  split <;> split <;> grind

theorem initialHit (valid : Feasible s.w s.cs s.M s.p)
    (lam : Laminar s.w.S s.w.keys) (f : Waiting s H v) :
    ∃ i j, hit s H blank blank = some (i,j) ∧ Conflict s H blank blank i j ∧
      (i = tip s.w H ∨ j = tip s.w H) := by
  cases e : hit s H blank blank with
  | some pair =>
    have h := conflict e
    refine ⟨pair.1,pair.2,rfl,h,?_⟩
    have t := h.2.2.2.2.2
    rw [zeroRole,zeroRole] at t
    split at t <;> split at t <;> grind
  | none =>
    obtain ⟨i,j,bad⟩ := witnessedEdge valid lam f
    obtain ⟨hi,hj⟩ := valid.support _ _ bad.1
    have m : (i,j) ∈ pool s.w :=
      List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩
    exact False.elim (List.find?_eq_none.mp e _ m (offense.mpr bad))

variable [DecidableLE P]

theorem first (sc : Scalars P) (valid : Feasible s.w s.cs s.M s.p)
    (lam : Laminar s.w.S s.w.keys) (f : Waiting s H v) :
    ∃ i j, scan sc s H blank blank = .encounter i j ∧ Conflict s H blank blank i j ∧
      (i = tip s.w H ∨ j = tip s.w H) := by
  obtain ⟨i,j,h,c,t⟩ := initialHit valid lam f
  have n : negative s H blank = none := by
    apply List.find?_eq_none.mpr
    intro _ _
    simp [blank]
  exact ⟨i,j,by simp [scan,n,h],c,t⟩

#print axioms bare
#print axioms zeroMark
#print axioms zeroKids
#print axioms zeroRole
#print axioms rootNoChild
#print axioms witnessedEdge
#print axioms initialHit
#print axioms first

end RebuildStart
