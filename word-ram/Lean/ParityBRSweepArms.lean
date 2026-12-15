import ParityBRSweep

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Under separation by the perturbed prices, only the central edge
can join labeled ports on the two sides. The terminal ranks can
occur in either order and neither arm needs to be scanned first. -/
namespace ParityBRSweepArms
open ParityBR ParityBRUnique ParityPD ParityBRPath ParityBRSweep
variable {V : Type} {G : Graph V} {f : Frame V}
  {W J L K B X Y : List V} {v x y u : V} {p : Part V} {time : Nat}

def Central (G : Graph V) (f : Frame V) (X Y : List V) (x y : V) :=
  ∀ i ∈ X, ∀ j ∈ Y, f.label i → f.label j → G.edge i j → i = x ∧ j = y

variable (scene : Scene G f)
include scene

theorem reflect (h : Central G f X Y x y) : Central G f Y X y x :=
  fun _ hi _ hj p q e => (h _ hj _ hi q p (scene.rev _ _ e)).symm

theorem center (a : End G f W Y J x) (b : End G f W X K y)
    (l : J ⊆ X) (r : K ⊆ Y) (nd : (J ++ K).Nodup)
    (h : Central G f X Y x y) (chosen : G.edge x y) :
    Pairing G J K := by
  obtain ⟨o,j,s⟩ := a
  obtain ⟨q,k,t⟩ := b
  apply extend (v:=x) (s:=y) (ok:=o) (ok':=q) (J:=J) (I:=K) (W:=W) _ (empty G)
  refine ⟨⟨?_,?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩,j,k,.inr (fun _ h => h),
    chosen,scene.rev _ _ chosen,?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun e => j.inc e) (fun e => k.inc e)
  · intro i; simp
  · exact fun i hi hk => (List.nodup_append.mp nd).2.2 i hi i hk rfl
  · intro i hi z hz no e
    have mem := (List.mem_append.mp hz).resolve_left no
    obtain ⟨ai,oi⟩ := s i hi z (r mem) e
    obtain ⟨az,oz⟩ := t z mem i (l hi) (scene.rev _ _ e)
    obtain ⟨rfl,rfl⟩ := h i (l hi) z (r mem) ai az e
    refine ⟨oi.resolve_right (by omega),?_⟩
    intro _
    exact ⟨mem,oz.resolve_right (by omega)⟩

theorem add_side (a : Step G f W Y time J v p L)
    (t : Arm G f W Y time (End G f W Y) p.j p.x L x)
    (b : Arm G f W X time (End G f W X) K u B y)
    (l : J ++ (cells p ++ L) ⊆ X) (r : K ++ B ⊆ Y)
    (nd : ((J ++ (cells p ++ L)) ++ (K ++ B)).Nodup)
    (h : Central G f X Y x y) (head : f.rank v < f.rank u ∨ B = [])
    (ih : Pairing G (p.j ++ L) (K ++ B)) :
    Pairing G (J ++ (cells p ++ L)) (K ++ B) := by
  obtain ⟨lb,_,lab⟩ := space b
  have la := (space (Arm.next a t)).1
  apply attach scene a (tail t) _ ih
  · intro i hi j hj out absent e
    have right : j ∈ K ++ B :=
      (List.mem_append.mp hj).resolve_left (fun inL => absent ((List.mem_append.mp inL).resolve_left out))
    have xi := l (List.mem_append.mpr (.inl hi))
    have yj := r right
    obtain ⟨li,oi⟩ := a.opposite i hi j yj e
    have notEarly : f.rank v < f.rank i := by
      rcases List.mem_append.mp right with early|later
      · have lj := lab j early i xi (scene.rev _ _ e)
        rw [(h i xi j yj li lj e).1]
        exact Nat.lt_of_lt_of_le a.pd.order (ParityBRSecond.increasing (tail t))
      · rcases head with lt|done
        · apply Classical.byContradiction; intro hn
          exact prior (tail b) i li (by omega) j later ((scene.edge _ _).mp e)
        · rw [done] at later; contradiction
    exact ⟨oi.resolve_right (by omega),by intro eq; rw [eq] at notEarly; omega⟩
  · simp only [cells,List.append_assoc] at nd
    obtain ⟨_,nd',dis⟩ := List.nodup_append.mp nd
    have sep := (List.nodup_append.mp nd').2.2
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun e => la e) (fun e => lb e)
    · intro i; simp only [cells,List.mem_append]; grind
    · exact fun i hi hj => dis i hi i (List.mem_append.mpr (.inl hj)) rfl
    · intro i hi hj
      apply dis i hj i _ rfl
      apply List.mem_append.mpr
      exact .inr (by simpa only [List.append_assoc] using hi)
    · intro i hi hj
      exact sep i hj i (by simpa only [List.append_assoc] using hi) rfl

theorem induct_pair (x y : V) (h : Central G f X Y x y) (chosen : G.edge x y)
    (N : Nat)
    (a : Arm G f W Y time (End G f W Y) J v L x)
    (b : Arm G f W X time (End G f W X) K u B y)
    (l : J ++ L ⊆ X) (r : K ++ B ⊆ Y)
    (nd : ((J ++ L) ++ (K ++ B)).Nodup) (len : L.length + B.length = N) :
    Pairing G (J ++ L) (K ++ B) := by
  induction N using Nat.strongRecOn generalizing J v L K u B with
  | ind N ih =>
    cases a with
    | last first =>
      cases b with
      | last second =>
        simp only [List.append_nil] at l r nd ⊢
        exact center scene first second l r nd h chosen
      | @next K u q R _ d t =>
        apply ParityBRPath.flip
        apply add_side scene d t (.last first) r l (flips nd) (reflect scene h) (.inr rfl)
        apply ParityBRPath.flip
        apply ih (0+R.length) _ (.last first) t l (drop_left r) (flips (drop_pair (flips nd))) rfl
        have := List.length_pos_of_mem d.useI.mem
        simp only [cells,List.length_append,List.length_nil] at len
        omega
    | @next J v p L _ a t =>
      have smaller : L.length + B.length < N := by
        have := List.length_pos_of_mem a.useI.mem
        simp only [cells,List.length_append] at len
        omega
      by_cases can : f.rank v < f.rank u ∨ B = []
      · exact add_side scene a t b l r nd h can
          (ih _ smaller t b (drop_left l) r (drop_pair nd) rfl)
      have neq : f.rank v ≠ f.rank u := by
        intro eq
        cases b with
        | last => exact can (.inr rfl)
        | next d _ =>
          have e := scene.inj v u a.pd.fromLabel d.pd.fromLabel eq
          exact (List.nodup_append.mp nd).2.2 v (List.mem_append.mpr (.inl a.useJ.mem))
            u (List.mem_append.mpr (.inl d.useJ.mem)) e
      have earlier : f.rank u < f.rank v := by omega
      cases b with
      | last => exact False.elim (can (.inr rfl))
      | @next K u q R _ d t' =>
        apply ParityBRPath.flip
        apply add_side scene d t' (.next a t) r l (flips nd) (reflect scene h) (.inl earlier)
        apply ParityBRPath.flip
        apply ih ((cells p ++ L).length+R.length) _ (.next a t) t' l (drop_left r)
          (flips (drop_pair (flips nd))) rfl
        have := List.length_pos_of_mem d.useI.mem
        simp only [cells,List.length_append] at len ⊢
        omega


open ParityBRRoute ParityBRSecond
variable {D Q R : Type} {g : ParityGuard.Frame V D Q}
    {S T : D → Prop} {boundary : V → Prop}

theorem ap3 [DecidableEq V] [DecidableEq D] (F : ParityForest.Forest g R) (dict : Dictionary G f W)
    {other : V → Prop}
    (a : Route f G W boundary (prior_to f time) J v L x)
    (b : Route f G W other (prior_to f time) K u B y)
    (oJ : f.output J) (eJ : J.getLast? = some v)
    (oK : f.output K) (eK : K.getLast? = some u)
    (inc : (J ++ L) ++ (K ++ B) ⊆ W) (nd : ((J ++ L) ++ (K ++ B)).Nodup)
    (lhs : Region F (J ++ L) S) (rhs : Region F (K ++ B) T)
    (disjoint : ∀ k, S k → ¬T k)
    (edge : Bridge F G f (J ++ L) (K ++ B) x y) :
    Unique G (fun i => i ∈ (J ++ L) ++ (K ++ B)) := by
  obtain ⟨l,r,dis⟩ := List.nodup_append.mp nd
  have left : J ++ L ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inl hi))
  have right : K ++ B ⊆ W := fun _ hi => inc (List.mem_append.mpr (.inr hi))
  have key : Central G f (J ++ L) (K ++ B) x y :=
    fun _ h _ k => only F lhs rhs disjoint edge h k
  exact induct_pair scene x y key edge.edge _
    (meeting_arm dict a oJ eJ l left right (fun i h t => dis i h i t rfl))
    (meeting_arm dict b oK eK r right left (fun i h t => dis i t i h rfl))
    (fun _ h => h) (fun _ h => h) nd rfl

#print axioms reflect
#print axioms center
#print axioms add_side
#print axioms induct_pair
#print axioms ap3
end ParityBRSweepArms
