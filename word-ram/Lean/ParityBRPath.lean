import ParityBRUnique

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Induction on both labeled branches (IK Lemma 8.2)
PD3 applies to the part after the first J. Potential neighbors in the
opposite first J are treated using the explicit sweep condition, including
the case where one branch has already reached the central edge.
-/
namespace ParityBRPath
open ParityBR ParityBRUnique ParityPD
variable {V : Type} {G : Graph V} {f : Frame V}
  {W O J L K B X Y : List V} {v x y u : V} {p : Part V}
  {stop : List V → V → Prop} {time : Nat}

structure Scene (G : Graph V) (f : Frame V) : Prop where
  edge : ∀ i j, G.edge i j ↔ f.edge i j
  rev : ∀ i j, G.edge i j → G.edge j i
  inj : ∀ i j, f.label i → f.label j → f.rank i = f.rank j → i = j

/-- At the opposite branch only labeled candidate positions can be
external neighbors of J. The order is needed on eligible exits only. -/
def Ports (G : Graph V) (f : Frame V) (O J : List V) (v : V) (ok : V → Prop) :=
  ∀ i ∈ J, ∀ j ∈ O, G.edge i j → f.label i ∧ (ok i ∨ f.rank i < f.rank v)

structure Step (G : Graph V) (f : Frame V) (W O : List V) (time : Nat)
    (J : List V) (v : V) (p : Part V) (L : List V) where
  ok : V → Prop
  allow : V → Prop
  useJ : Block G W J v ok
  useI : Block G W p.i p.y allow
  small : OneCut G W p.i
  pd : Link f v p
  earlier : ∀ i ∈ J, ∀ j ∈ cells p ++ L, G.edge i j →
    ok i ∨ (f.label i ∧ f.rank i < f.rank v)
  receive : ∀ j ∈ p.i, G.edge v j → allow j ∨ f.before p.i j
  opposite : Ports G f O J v ok
  scanned : f.rank v < time

def End (G : Graph V) (f : Frame V) (W O J : List V) (v : V) :=
  ∃ ok, Block G W J v ok ∧ Ports G f O J v ok

/-- Terminal condition is left open so the same induction also handles
a prefix ending at a retired vertex where only BR4 is available. -/
inductive Arm (G : Graph V) (f : Frame V) (W O : List V) (time : Nat)
    (stop : List V → V → Prop) : List V → V → List V → V → Prop where
  | last {J : List V} {v : V} (h : stop J v) : Arm G f W O time stop J v [] v
  | next {J : List V} {v : V} {p : Part V} {L : List V} {x : V} (a : Step G f W O time J v p L)
      (tail : Arm G f W O time stop p.j p.x L x) :
      Arm G f W O time stop J v (cells p ++ L) x

theorem tail (a : Arm G f W O time stop J v L x) : Tail f v L x := by
  induction a with
  | last => exact .stop _
  | next h _ ih => exact .next h.pd ih

theorem prior (a : Tail f v L x) (i : V) (h : f.label i) (early : f.rank i < f.rank v)
    (j : V) (hj : j ∈ L) : ¬ f.edge i j := by
  induction a with
  | stop => contradiction
  | next l _ ih =>
    rcases List.mem_append.mp hj with left|right
    · exact l.pd3 i h early j left
    · exact ih (Nat.lt_trans early l.order) right

theorem space (a : Arm G f W O time (End G f W O) J v L x) :
    J ++ L ⊆ W ∧ v ∈ J ∧ (∀ i ∈ J, ∀ j ∈ O, G.edge i j → f.label i) := by
  induction a with
  | last h =>
    obtain ⟨_,r,b⟩ := h
    exact ⟨by simpa using r.inc,r.mem,fun i hi j hj e => (b i hi j hj e).1⟩
  | next a _ ih =>
    refine ⟨?_,a.useJ.mem,fun i hi j hj e => (a.opposite i hi j hj e).1⟩
    intro i hi
    simp only [cells,List.mem_append] at hi
    rcases hi with h|(h|h)|h
    · exact a.useJ.inc h
    · exact a.useI.inc h
    · exact ih.1 (List.mem_append.mpr (.inl h))
    · exact ih.1 (List.mem_append.mpr (.inr h))

variable (scene : Scene G f)
include scene

theorem protect (a : Step G f W O time J v p L) (later : Tail f p.x L x)
    (i : V) (hi : i ∈ J) (j : V) (hj : j ∈ cells p ++ L) (e : G.edge i j) :
    a.ok i ∧ (i = v → j ∈ p.i ∧ a.allow j) := by
  have member : j ∈ p.i ∨ j ∈ p.j ++ L := by
    simpa only [cells,List.append_assoc,List.mem_append] using hj
  constructor
  · rcases a.earlier i hi j hj e with h|⟨lab,lt⟩
    · exact h
    · exact False.elim (prior (.next a.pd later) i lab lt j hj ((scene.edge _ _).mp e))
  · intro he
    subst i
    have h := (scene.edge _ _).mp e
    rcases member with h'|h'
    · exact ⟨h',(a.receive j h' e).resolve_right (a.pd.pd4i j h' · h)⟩
    · rcases List.mem_append.mp h' with r|r
      · exact False.elim (a.pd.pd4j j r h)
      · exact False.elim (prior later v a.pd.fromLabel a.pd.order j r h)

variable {live rest : V → Prop}
theorem attach (a : Step G f W O time J v p L) (later : Tail f p.x L x)
    (d : Split W J p.i live rest) (old : Unique G rest)
    (other : ∀ i ∈ J, ∀ j, live j → j ∉ J → j ∉ cells p ++ L →
      G.edge i j → a.ok i ∧ i ≠ v) : Unique G live := by
  apply extend (v:=v) (s:=p.y) (ok:=a.ok) (ok':=a.allow) (J:=J) (I:=p.i) (W:=W) _ old
  have e := (scene.edge _ _).mpr a.pd.pd1
  refine ⟨d,a.useJ,a.useI,.inl a.small,e,scene.rev _ _ e,?_⟩
  intro i hi j hj out edge
  by_cases onPath : j ∈ cells p ++ L
  · exact protect scene a later i hi j onPath edge
  · have h := other i hi j hj out onPath edge
    exact ⟨h.1,fun eq => (h.2 eq).elim⟩

def Final {W : List V} (G : Graph V) (J : List V) (v : V) := v ∈ J ∧ J ⊆ W ∧ Unique G (holes J v)

theorem one_branch (a : Arm G f W O time (Final (W:=W) G) J v L x)
    (nd : (J ++ L).Nodup) : x ∈ J ++ L ∧ (J ++ L) ⊆ W ∧ Unique G (holes (J ++ L) x) := by
  induction a with
  | last h => simpa [Final] using h
  | @next J v p L x a t ih =>
    simp only [cells,List.append_assoc] at nd ⊢
    obtain ⟨ndJ,nd',dis⟩ := List.nodup_append.mp nd
    obtain ⟨_,nd'',sep⟩ := List.nodup_append.mp nd'
    obtain ⟨mem,sub,uniq⟩ := ih nd''
    have all : J ++ (p.i ++ (p.j ++ L)) ⊆ W := by
      intro i hi
      rcases List.mem_append.mp hi with h|h
      · exact a.useJ.inc h
      rcases List.mem_append.mp h with h|h
      · exact a.useI.inc h
      · exact sub h
    refine ⟨by simp [mem],all,?_⟩
    apply attach scene a (tail t) _ uniq
    · intro i hi j hj out absent _
      have k := (List.mem_append.mp hj.1).resolve_left out
      exact False.elim (absent (by simpa only [cells,List.append_assoc] using k))
    · refine ⟨fun i h => all h.1,?_,?_,?_,?_⟩
      · intro i
        have j : i ∈ J → i ≠ x := fun h => dis i h x (List.mem_append.mpr (.inr mem))
        have k : i ∈ p.i → i ≠ x := fun h => sep i h x mem
        simp only [holes,List.mem_append]
        grind
      · exact fun i hi h => dis i hi i (List.mem_append.mpr (.inl h)) rfl
      · exact fun i hi h => dis i h i (List.mem_append.mpr (.inr hi.1)) rfl
      · exact fun i hi h => sep i h i hi.1 rfl

/-- An earlier processed labeled vertex is clear toward the labels of the
opposite arm. The actual data structure need not evaluate all these pairs. -/
def Sweep (G : Graph V) (f : Frame V) (X Y : List V) (time : Nat) :=
  ∀ i ∈ X, ∀ j ∈ Y, f.label i → f.label j → G.edge i j →
    time ≤ f.rank i ∧ time ≤ f.rank j

theorem mirror (h : Sweep G f X Y time) : Sweep G f Y X time :=
  fun _ hi _ hj p q e => (h _ hj _ hi q p (scene.rev _ _ e)).symm

/-- Rank minimality among labeled neighbors in the opposite branch at
the time the pivot is chosen. -/
def Chosen (G : Graph V) (f : Frame V) (Y : List V) (x y : V) :=
  G.edge x y ∧ ∀ j ∈ Y, f.label j → G.edge x j → f.rank y ≤ f.rank j

def Pairing (G : Graph V) (U R : List V) := Unique G (fun i => i ∈ U ++ R)

omit scene in
theorem flip (a : Pairing G X Y) : Pairing G Y X :=
  retype (fun i => by simp [List.mem_append,or_comm]) a

omit scene in
theorem flips (a : (X ++ Y).Nodup) : (Y ++ X).Nodup := by
  obtain ⟨x,y,h⟩ := List.nodup_append.mp a
  exact List.nodup_append.mpr ⟨y,x,fun i hi j hj e => h j hj i hi e.symm⟩

/-- Two terminal J-blocks meet directly. There is no positive-cut
assumption on either entire block in this case. -/
theorem terminal (a : End G f W Y J x) (b : End G f W X K y)
    (l : J ⊆ X) (r : K ⊆ Y) (nd : (J ++ K).Nodup)
    (h : Sweep G f X Y (f.rank x)) (chosen : Chosen G f Y x y) :
    Pairing G J K := by
  obtain ⟨o,j,s⟩ := a
  obtain ⟨q,k,t⟩ := b
  apply extend (v:=x) (s:=y) (ok:=o) (ok':=q) (J:=J) (I:=K) (W:=W) _ (empty G)
  refine ⟨⟨?_,?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩,j,k,.inr (fun _ h => h),
    chosen.1,scene.rev _ _ chosen.1,?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (fun e => j.inc e) (fun e => k.inc e)
  · intro i; simp
  · exact fun i hi hk => (List.nodup_append.mp nd).2.2 i hi i hk rfl
  · intro i hi z hz no e
    have mem := (List.mem_append.mp hz).resolve_left no
    obtain ⟨ai,oi⟩ := s i hi z (r mem) e
    obtain ⟨az,oz⟩ := t z mem i (l hi) (scene.rev _ _ e)
    have low := (h i (l hi) z (r mem) ai az e).1
    refine ⟨oi.resolve_right (by omega),?_⟩
    intro ie; subst i
    have late := chosen.2 z (r mem) az e
    exact ⟨mem,oz.resolve_right (by omega)⟩

theorem add_arm (a : Step G f W Y time J v p L)
    (t : Arm G f W Y time (End G f W Y) p.j p.x L x)
    (b : Arm G f W X time (End G f W X) K u B y)
    (l : J ++ (cells p ++ L) ⊆ X) (r : K ++ B ⊆ Y)
    (nd : ((J ++ (cells p ++ L)) ++ (K ++ B)).Nodup)
    (h : Sweep G f X Y time) (head : f.rank v < f.rank u ∨ B = [])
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
        exact Nat.lt_of_lt_of_le a.scanned (h i xi j yj li lj e).1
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

omit scene in
theorem suffix {D A : List V} (sub : D ++ A ⊆ X) : A ⊆ X :=
  fun _ h => sub (List.mem_append.mpr (.inr h))

omit scene in
theorem drop_pair (a : ((J ++ (cells p ++ L)) ++ (K ++ B)).Nodup) :
    ((p.j ++ L) ++ (K ++ B)).Nodup := by
  simp only [cells,List.append_assoc] at a ⊢
  exact (List.nodup_append.mp (List.nodup_append.mp a).2.1).2.1

omit scene in
theorem drop_left (a : J ++ (cells p ++ L) ⊆ X) : p.j ++ L ⊆ X := by
  simp only [cells,List.append_assoc] at a
  exact suffix (suffix a)

theorem recurse (x y : V) (h : Sweep G f X Y (f.rank x)) (chosen : Chosen G f Y x y)
    (N : Nat)
    (a : Arm G f W Y (f.rank x) (End G f W Y) J v L x)
    (b : Arm G f W X (f.rank x) (End G f W X) K u B y)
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
        exact terminal scene first second l r nd h chosen
      | @next K u q R _ d t =>
        apply flip
        apply add_arm scene d t (.last first) r l (flips nd) (mirror scene h) (.inr rfl)
        apply flip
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
      · exact add_arm scene a t b l r nd h can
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
        apply flip
        apply add_arm scene d t' (.next a t) r l (flips nd) (mirror scene h) (.inl earlier)
        apply flip
        apply ih ((cells p ++ L).length+R.length) _ (.next a t) t' l (drop_left r)
          (flips (drop_pair (flips nd))) rfl
        have := List.length_pos_of_mem d.useI.mem
        simp only [cells,List.length_append] at len ⊢
        omega

theorem joined (x y : V)
    (a : Arm G f W (K ++ B) (f.rank x) (End G f W (K ++ B)) J v L x)
    (b : Arm G f W (J ++ L) (f.rank x) (End G f W (J ++ L)) K u B y)
    (nd : ((J ++ L) ++ (K ++ B)).Nodup)
    (sweep : Sweep G f (J ++ L) (K ++ B) (f.rank x))
    (chosen : Chosen G f (K ++ B) x y) :
    Unique G (fun i => i ∈ (J ++ L) ++ (K ++ B)) :=
  recurse scene x y sweep chosen _ a b (fun _ a => a) (fun _ b => b) nd rfl

#print axioms tail
#print axioms prior
#print axioms space
#print axioms protect
#print axioms attach
#print axioms one_branch
#print axioms mirror
#print axioms flip
#print axioms flips
#print axioms terminal
#print axioms add_arm
#print axioms suffix
#print axioms drop_pair
#print axioms drop_left
#print axioms recurse
#print axioms joined
end ParityBRPath
