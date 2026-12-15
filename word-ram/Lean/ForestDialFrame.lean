import ForestDialKeys

/-!
A frame for the *whole* physical matrix. The velocity signs of the
hidden real gate and hidden tip are positive. The exterior bud is
negative. When a moving cut covers an endpoint, its signed price is
stationary and the height motion comes from the cut.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ParityPriceMotion ParityBud ParityGuard ParityClipRay ParityShieldPort
  ParityProgressWitness
open Classical hiding choice
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {x y k : Nat} (q : Post w)
  {R : Nat → Prop} {L : List Nat}

noncomputable def duty (R : Nat → Prop) (L : List Nat) (x : Nat) : Role :=
  if q.positive R x then .plus else if x/2 ∈ L then .idle else .minus

noncomputable def vertex (R : Nat → Prop) (L : List Nat) (x : Nat) : Role :=
  if q.covered x then .idle else q.duty R L x

noncomputable def front (R : Nat → Prop) (L : List Nat) : Frame Nat (Option Nat) (Lex P) where
  block x := if q.grouped x then none else some (x/2)
  pos x := decide (x ∈ t.B ++ ParityLayout.dr (q.ds.map q.pairAt))
  role := q.duty R L
  h := q.reduced

theorem groupEq (eq : x/2 = y/2) : q.grouped x ↔ q.grouped y := by
  have a : x = tip u ∨ x = bud u ↔ x/2 = slot u := by unfold bud tip slot; omega
  have b : y = tip u ∨ y = bud u ↔ y/2 = slot u := by unfold bud tip slot; omega
  rw [grouped,grouped,a,b,eq]

theorem separate :
    Outside (q.front R L) x y ↔ q.between x y := by
  change (if q.grouped x then none else some (x/2)) ≠
    (if q.grouped y then none else some (y/2)) ↔ _
  have := q.groupEq (x:=x) (y:=y)
  unfold between
  split <;> split <;> grind

theorem original (run : q.Reach R L) (m : x/2 ∈ cuts u t) : R x := by
  apply q.keep run
  right
  exact (plus u t.B z.h z.forest x).mpr
    ⟨(List.mem_filter.mp m).1,.inl (enabled u t _ m).2⟩

theorem coveredPlus (run : q.Reach R L) (m : q.covered x) : q.positive R x :=
  m.elim Or.inr (fun mc => .inl (q.original run mc))

theorem plusAt :
    q.duty R L x = .plus ↔ q.positive R x := by
  unfold duty
  split <;> grind

theorem idleAt (h : q.duty R L x = .idle) : x/2 ∈ L := by
  unfold duty at h
  split at h <;> grind

theorem speed (run : q.Reach R L) (x : Nat) :
    Speed q.area q.cs q.turn (q.vertex R L) (q.duty R L) x := by
  unfold Speed
  rw [q.oneLayer]
  by_cases h : q.covered x
  · exact .inr ⟨.minus,ite_eq_left h,ite_eq_left h,(q.plusAt.mpr (q.coveredPlus run h))⟩
  exact .inl ⟨ite_eq_right h,(ite_eq_right h).symm⟩

theorem keysPerm :
    (q.cs.map (cutId u)).Perm (keys u t) := by
  have p := q.perm.map (cutId u)
  rw [List.map_cons,show cutId u (slot u) = none by rw [cutId,ite_eq_left rfl]] at p
  have eq : (cuts u t).map (cutId u) = (cuts u t).map some :=
    List.map_congr_left (fun k hk => ite_eq_right (slots _ hk))
  rw [eq] at p
  exact p

theorem priceIdentities (x y : Nat) :
    sep q.area (rates u z) q.cs x y = charge u t z x y ∧
    height q.area q.cs q.signed (rates u z) x = q.reduced x := by
  have p (ks : List Nat) :
      sep q.area (rates u z) ks x y = sep q.zone (rate z) (ks.map (cutId u)) x y ∧
      depth q.area (rates u z) ks x = depth q.zone (rate z) (ks.map (cutId u)) x := by
    induction ks with
    | nil => exact ⟨rfl,rfl⟩
    | cons k ks ih =>
      rw [List.map_cons,sep,sep,depth,depth,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  have a {js ks : List (Option Nat)} (m : js.Perm ks) :
      sep q.zone (rate z) js x y = sep q.zone (rate z) ks x y ∧
      depth q.zone (rate z) js x = depth q.zone (rate z) ks x := by
    induction m with
    | nil => exact ⟨rfl,rfl⟩
    | cons k _ ih => rw [sep,sep,depth,depth,ih.1,ih.2]; exact ⟨rfl,rfl⟩
    | swap j k l => simp only [sep,depth]; grind
    | trans _ _ ih ij => exact ⟨ih.1.trans ij.1,ih.2.trans ij.2⟩
  have e := a q.keysPerm
  rw [(p q.cs).1,e.1,q.chargeEq,height,(p q.cs).2,e.2]
  exact ⟨rfl,q.heightEq x⟩

theorem nonnegative (k : Nat) (m : k ∈ q.cs) : 0 ≤ rates u z k := by
  rcases q.every.mp m with rfl|m
  · rw [zero]; exact Std.le_refl _
  rw [rates,cutId,ite_eq_right (slots _ m),rate]
  exact w.nn

theorem feasibleFrame (v : ParityPriceEvent.Valid u sc t) (ok : Prepared q) :
    ParityGuard.Feasible (q.front R L) q.table := by
  intro i j d nz
  have e := q.feasible v ok i j (.inl nz)
  rw [q.chargeEq,separated (q.separate.mp d).1,signed,signed] at e
  change 0 ≤ q.reduced i + q.reduced j
  grind

theorem closedFrame (h : q.Strict R L) : ParityGuard.Closed (q.front R L) q.table := by
  intro i j d use eq
  apply Classical.byContradiction
  intro nz
  have aux {x y : Nat} (p : q.duty R L x = .plus)
      (r : q.duty R L y = .plus ∨ q.duty R L y = .idle)
      (e : q.between x y) (a : Touch q.table x y) : 0 < q.reduced x + q.reduced y := by
    have b := h x y (q.plusAt.mp p) (r.imp q.plusAt.mp q.idleAt) e a
    rw [q.chargeEq,separated e.1,signed,signed] at b
    grind
  change q.reduced i + q.reduced j = 0 at eq
  have ne := q.separate.mp d
  rcases use with ⟨p,r⟩|⟨p,r⟩|⟨p,r⟩
  · have := aux p (.inl r) ne (.inl nz); grind
  · have := aux p (.inr r) ne (.inl nz); grind
  have := aux r (.inr p) ⟨ne.1.symm,fun e => ne.2 e.symm⟩ (.inr nz)
  grind
#print axioms groupEq
#print axioms separate
#print axioms original
#print axioms coveredPlus
#print axioms plusAt
#print axioms idleAt
#print axioms speed
#print axioms keysPerm
#print axioms priceIdentities
#print axioms nonnegative
#print axioms feasibleFrame
#print axioms closedFrame

end ForestLine.Post
