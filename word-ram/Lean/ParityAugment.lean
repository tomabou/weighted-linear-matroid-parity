import ParityBRPath
import ParityTight
import ParityConcurrent
import ParityPeelPass

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Two ordered search arms -> unique ordinary matching -> simultaneous
masked copies -> pivot -> real basis and representation. Every subfamily
of the new dummy pairs also has a nonsingular post-pivot minor.
-/
namespace ParityAugment
open Lean.Grind ParityBR ParityBRPath ParityNonzero ParityRank ParityBridge
  ParityCopies ParityInsertAug ParityPeelPass
variable {V F K P R : Type} [Field F] {G : Graph V} {f : ParityPD.Frame V}
  {A : R → V → F} {rs : List R} {M N₀ K₀ B₀ : V → V → F}
  {X Y Z H L D E B N B' N' U W J T : List V} {m : V → V} {support : V → V → Prop}

def Same (M M' : V → V → F) (X Y : List V) :=
  ∀ i ∈ X, ∀ j ∈ Y, M i j = M' i j

theorem transfer (eq : Same M N₀ X Y) (o : Only M X Y m) : Only N₀ X Y m := by
  have equiv (n : V → V) : Pair M X Y n ↔ Pair N₀ X Y n := by
    constructor
    · intro a
      refine ⟨?_,a.col⟩
      intro i hi
      obtain ⟨h,p,q⟩ := a.row i hi
      exact ⟨h,p,by rwa [←eq i hi _ h]⟩
    · intro a
      refine ⟨?_,a.col⟩
      intro i hi
      obtain ⟨h,p,q⟩ := a.row i hi
      exact ⟨h,p,by rwa [eq i hi _ h]⟩
  exact ⟨(equiv m).mp o.1,fun n hn => o.2 _ ((equiv n).mpr hn)⟩

def Realizes (support : V → V → Prop) (M : V → V → F) (X Y : List V) :=
  ∀ i ∈ X++Y, ∀ j ∈ X++Y, support i j ↔ edge M X Y i j

theorem identify (e : Realizes support M X Y) :
    Match (ParityTight.plain support) (fun i => i ∈ X++Y) m ↔
      Match (graph M X Y) (fun i => i ∈ X++Y) m := by
  constructor
  · intro a
    exact ⟨a.maps,a.inv,a.non,fun i hi =>
      (e _ hi _ (a.maps i hi)).mp (a.edge _ hi),fun _ h => False.elim h⟩
  · intro a
    exact ⟨a.maps,a.inv,a.non,fun i hi =>
      (e _ hi _ (a.maps i hi)).mpr (a.edge _ hi),fun _ h => False.elim h⟩

variable [DecidableEq V]
section Dual
variable [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
theorem forced (d : ParityTight.Dual G support K P)
    (e : Realizes support M X Y) (nd : (X++Y).Nodup)
    (h : Unique G (fun i => i ∈ X++Y)) :
    ∃ m, Match G (fun i => i ∈ X++Y) m ∧ Only M X Y m := by
  obtain ⟨m,u,hu⟩ := h
  refine ⟨m,u,to_pair nd ((identify e).mp (ParityTight.forget d u)),?_⟩
  intro n hn i hi
  exact hu n (ParityTight.promote d nd u ((identify e).mpr (as_match nd hn))) i
    (List.mem_append.mpr (.inl hi))

structure Route (G : Graph V) (f : ParityPD.Frame V) (X Y : List V) where
  world : List V
  J₁ : List V
  L₁ : List V
  J₂ : List V
  L₂ : List V
  u : V
  v : V
  x : V
  y : V
  scene : Scene G f
  a : Arm G f world (J₂++L₂) (f.rank x) (End G f world (J₂++L₂)) J₁ v L₁ x
  b : Arm G f world (J₁++L₁) (f.rank x) (End G f world (J₁++L₁)) J₂ u L₂ y
  layout : ((J₁++L₁)++(J₂++L₂)).Perm (X++Y)
  sweep : Sweep G f (J₁++L₁) (J₂++L₂) (f.rank x)
  first : Chosen G f (J₂++L₂) x y

omit [DecidableEq V] [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem path (r : Route G f X Y) (nd : (X++Y).Nodup) : Unique G (fun i => i ∈ X++Y) := by
  have eq : (fun i => i ∈ X ++ Y) = (fun i => i ∈ (r.J₁++r.L₁)++(r.J₂++r.L₂)) :=
    funext (fun _ => propext r.layout.mem_iff.symm)
  rw [eq]
  exact joined r.scene r.x r.y r.a r.b (r.layout.nodup_iff.mpr nd) r.sweep r.first

theorem old_minor (r : Route G f X Y) (d : ParityTight.Dual G support K P)
    (e : Realizes support M X Y) (nd : (X++Y).Nodup) :
    X.length = Y.length ∧ ParityOptimal.minor M X Y ≠ 0 ∧ Free M X Y := by
  obtain ⟨m,_,o⟩ := forced d e nd (path r nd)
  obtain ⟨size,h⟩ := regular nd o
  exact ⟨size,h,ParityConverse.minor_free _ _ _ h⟩
end Dual

variable (s : ParityPeel.Labels B N B' N' D E U W J T H L Z)
include s
omit [DecidableEq V] in
theorem disjoint : (((L++U)++J)++((Z++W)++T)).Nodup := by
  have p := ParityPeel.split_before s
  have q := ParityPeel.split_after s
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp (p.nodup_iff.mp s.before)).2.1,
    (List.nodup_append.mp (q.nodup_iff.mp s.after)).2.1,?_⟩
  rintro i hi j hj rfl
  exact ParityPeel.outside s i hj (p.mem_iff.mpr (List.mem_append.mpr (.inr hi)))

omit [DecidableEq V] in
theorem basic : ((L++U)++(Z++W)).Nodup := by
  have ⟨l,r,sep⟩ := List.nodup_append.mp (disjoint s)
  exact List.nodup_append.mpr ⟨(List.nodup_append.mp l).1,(List.nodup_append.mp r).1,
    fun i hi j hj => sep i (List.mem_append.mpr (.inl hi)) j (List.mem_append.mpr (.inl hj))⟩

variable (o : Only M (L++U) (Z++W) m) (c : Copies M (L++U) (Z++W) T m)
  (row : J.Perm (T.map c.row))

include o c row
theorem principal
    (prod : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M N₀)
    {S Q : List V} (part : T.Perm (Q++S)) : Free N₀ S (S.map c.row) := by
  have dr := (List.nodup_append.mp (disjoint s)).2.1
  have dc : ((Z++W)++Q).Nodup := by
    have t := (part.append_left (Z++W)).nodup_iff.mp dr
    rw [←List.append_assoc] at t
    exact (List.nodup_append.mp t).1
  have sub : Q ⊆ T := fun _ h => part.mem_iff.mpr (List.mem_append.mpr (.inl h))
  have ⟨bal,free⟩ := ParityConcurrent.every c (basic s) o Q sub dc (.refl _)
  have jr : J.Perm (Q.map c.row ++ S.map c.row) := by
    rw [←List.map_append]; exact row.trans (part.map _)
  exact ParityPeelSlice.copied s prod jr part free bal

theorem prefixes
    (prod : Product ((B++(D++U))++J) ((B'++(D++T))++W) (N'++(E++J)) M N₀)
    (ps : List (Gate V)) (cover : T.Perm (ps.map Gate.row))
    (twin : ∀ p ∈ ps, c.row p.row = p.col) : Prefixes N₀ [] ps := by
  intro a b e
  have part : T.Perm (b.map Gate.row ++ a.map Gate.row) := by
    rw [e,List.map_append] at cover
    exact cover.trans List.perm_append_comm
  have h := principal s o c row prod part
  have eq : (a.map Gate.row).map c.row = a.map Gate.col := by
    rw [List.map_map]
    exact List.map_congr_left (fun p hp => twin p (by rw [e]; simp [hp]))
  rw [eq] at h
  exact h

def Result (A : R → V → F) (rs : List R) (B B' N' D E U W J T : List V)
    (M : V → V → F) (row : V → V) : Prop :=
  ∃ G, (∀ S, Product ((B++(D++U))++J) ((B'++(D++T))++W) S M G) ∧
    Basis A rs B' ∧ (∃ L', Represents A rs B' N' (D++T) (E++J) G L') ∧
    (∀ S Q, T.Perm (Q++S) → Free G S (S.map row))

theorem step3 (old : Basis A rs B)
    (rep : Represents A rs B N (D++U) (E++W) M K₀)
    (unt : ParityPeel.Untouched M (L++U) (Z++W) D E) :
    Result A rs B B' N' D E U W J T M c.row := by
  have nd := basic s
  obtain ⟨bal,det⟩ := regular nd o
  have dc := (List.nodup_append.mp (disjoint s)).2.1
  obtain ⟨big,full⟩ := ParityConcurrent.every c nd o T (fun _ h => h) dc row
  obtain ⟨G,prod,base,chart⟩ :=
    ParityPeel.preserved s old rep unt (ParityConverse.minor_free _ _ _ det) bal full big
  exact ⟨G,prod,base,chart,fun _ _ part => principal s o c row (prod _) part⟩

omit o c row in
theorem augment [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
    [Std.LawfulOrderLT P] [OrderedAdd P]
    (r : Route G f (L++U) (Z++W)) (d : ParityTight.Dual G support K P)
    (e : Realizes support M (L++U) (Z++W)) :
    ∃ m, Match G (fun i => i ∈ (L++U)++(Z++W)) m ∧
      ∀ (M' : V → V → F), Same M M' (L++U) (Z++W) →
      ∀ (c' : Copies M' (L++U) (Z++W) T m), J.Perm (T.map c'.row) →
      Basis A rs B → Represents A rs B N (D++U) (E++W) M' K₀ →
      ParityPeel.Untouched M' (L++U) (Z++W) D E →
      Result A rs B B' N' D E U W J T M' c'.row := by
  obtain ⟨a,ha,ho⟩ := forced d e (basic s) (path r (basic s))
  exact ⟨a,ha,fun _ eq c' jr => step3 s (transfer eq ho) c' jr⟩

#print axioms transfer
#print axioms identify
#print axioms forced
#print axioms path
#print axioms old_minor
#print axioms disjoint
#print axioms basic
#print axioms principal
#print axioms prefixes
#print axioms step3
#print axioms augment
end ParityAugment
