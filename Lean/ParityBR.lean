import ParityEntrance

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# The two receiving blocks in IK Lemma 8.5, Case 1a
All perfect matchings are represented by the actual mate map on the listed
vertices. The crossing bound is required only for the designated positive cuts.
-/
namespace ParityBR
variable {V : Type}

structure Graph (V : Type) where
  edge : V → V → Prop
  pos : (V → Prop) → Prop

def Few (p : V → Prop) := ∀ i j, p i → p j → i = j

structure Match (G : Graph V) (live : V → Prop) (m : V → V) : Prop where
  maps : ∀ x, live x → live (m x)
  inv : ∀ x, live x → m (m x) = x
  non : ∀ x, live x → x ≠ m x
  edge : ∀ x, live x → G.edge x (m x)
  tight : ∀ c, G.pos c → Few fun x => live x ∧ c x ∧ ¬ c (m x)

variable {G : Graph V} {m : V → V} {live sub : V → Prop}

theorem restrict (M : Match G live m) (hs : ∀ i, sub i → live i)
    (closed : ∀ i, sub i → sub (m i)) : Match G sub m where
  maps := closed
  inv := fun x hx => M.inv x (hs x hx)
  non := fun x hx => M.non x (hs x hx)
  edge := fun x hx => M.edge x (hs x hx)
  tight := fun c hc i j p q => M.tight c hc i j ⟨hs i p.1,p.2⟩ ⟨hs j q.1,q.2⟩

variable {L W : List V} {Z : V → Prop} {x y a b t g : V}

theorem even [DecidableEq V] (M : Match G live m) (nd : L.Nodup)
    (bound : ∀ i ∈ L, live i) (closed : ∀ i ∈ L, m i ∈ L) :
    L.length % 2 = 0 := by
  generalize hlen : L.length = n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    subst n
    cases L with
    | nil => rfl
    | cons i is =>
      have hi := bound i List.mem_cons_self
      have ne := M.non i hi
      have eq := M.inv i hi
      have hj := (List.mem_cons.mp (closed i List.mem_cons_self)).resolve_left (Ne.symm ne)
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
      have len := List.length_erase_of_mem hj
      have pos := List.length_pos_of_mem hj
      have p := ih (is.erase (m i)).length (by rw [List.length_cons]; omega) (tail.erase _)
        (fun z hz => bound z (List.mem_cons_of_mem _ (tail.mem_erase_iff.mp hz).2))
        (by
          intro z hz
          obtain ⟨h₁,h₂⟩ := tail.mem_erase_iff.mp hz
          have zm := List.mem_cons_of_mem i h₂
          have ie := M.inv z (bound z zm)
          have e : m z ≠ i := fun e => h₁ (ie.symm.trans (congrArg m e))
          refine tail.mem_erase_iff.mpr ⟨?_,(List.mem_cons.mp (closed z zm)).resolve_left e⟩
          intro h
          have he := ie.symm.trans ((congrArg m h).trans eq)
          exact absent (he ▸ h₂)) rfl
      rw [List.length_cons]
      omega

def stays (W : List V) (Z : V → Prop) (i : V) := i ∈ W ∧ ¬ Z i

def leaves (L : List V) (Z : V → Prop) (m : V → V) (i : V) :=
  i ∈ L ∧ ¬Z i ∧ m i ∉ L

def OneCut (G : Graph V) (W L : List V) :=
  Few (fun i => i ∈ L) ∨
    ∃ c, G.pos c ∧ ∀ i ∈ W, c i ↔ i ∈ L

def Allowed (G : Graph V) (Z : V → Prop) :=
  ∀ c, G.pos c → Few (fun i => c i ∧ Z i)

theorem single_exit (M : Match G (stays W Z) m) (inc : L ⊆ W) (cut : OneCut G W L) :
    Few (leaves L Z m) := by
  intro i j hi hj
  rcases cut with one|⟨c,hc,e⟩
  · exact one i j hi.1 hj.1
  have one : ∀ u, leaves L Z m u → stays W Z u ∧ c u ∧ ¬ c (m u) := by
    intro u h
    have hu : stays W Z u := ⟨inc h.1,h.2.1⟩
    exact ⟨hu,(e u hu.1).mpr h.1,fun h' => h.2.2 ((e _ (M.maps u hu).1).mp h')⟩
  exact M.tight c hc i j (one i hi) (one j hj)

theorem single_loss (allowed : Allowed G Z) (inc : L ⊆ W) (cut : OneCut G W L) :
    Few (fun i => i ∈ L ∧ Z i) := by
  intro i j hi hj
  rcases cut with one|⟨c,hc,e⟩
  · exact one i j hi.1 hj.1
  exact allowed c hc i j ⟨(e i (inc hi.1)).mpr hi.1,hi.2⟩ ⟨(e j (inc hj.1)).mpr hj.1,hj.2⟩

theorem exclusion [DecidableEq V] (M : Match G (stays W Z) m)
    (inc : L ⊆ W) (cut : OneCut G W L) (allowed : Allowed G Z)
    (nd : L.Nodup) (odd : L.length % 2 = 1) (out : leaves L Z m y) :
    ∀ j ∈ L, ¬Z j := by
  intro j hj lost
  have ne : j ≠ y := fun h => out.2.1 (h ▸ lost)
  have hy : y ∈ L.erase j := nd.mem_erase_iff.mpr ⟨Ne.symm ne,out.1⟩
  have nd₁ := nd.erase j
  have dom : ∀ i ∈ (L.erase j).erase y, stays W Z i := by
    intro i hi
    obtain ⟨-,hi'⟩ := nd₁.mem_erase_iff.mp hi
    obtain ⟨e,h⟩ := nd.mem_erase_iff.mp hi'
    exact ⟨inc h,fun hz => e (single_loss allowed inc cut i j ⟨h,hz⟩ ⟨hj,lost⟩)⟩
  have closed : ∀ i ∈ (L.erase j).erase y, m i ∈ (L.erase j).erase y := by
    intro i hi
    have h := dom i hi
    obtain ⟨e,hi'⟩ := nd₁.mem_erase_iff.mp hi
    obtain ⟨-,mem⟩ := nd.mem_erase_iff.mp hi'
    have mout : m i ∈ L := by
      apply Classical.byContradiction
      intro hn
      exact e (single_exit M inc cut i y ⟨mem,h.2,hn⟩ out)
    apply nd₁.mem_erase_iff.mpr
    refine ⟨?_,nd.mem_erase_iff.mpr ⟨?_,mout⟩⟩
    · intro he
      exact out.2.2 (by rw [←he,M.inv i h]; exact mem)
    · intro he
      exact (M.maps i h).2 (he.symm ▸ lost)
  have parity := even M (nd₁.erase _) dom closed
  rw [List.length_erase_of_mem hy,List.length_erase_of_mem hj] at parity
  have := List.length_pos_of_mem hy
  rw [List.length_erase_of_mem hj] at this
  omega

theorem strip [DecidableEq V] (M : Match G (stays W Z) m)
    (inc : L ⊆ W) (cut : OneCut G W L) (allowed : Allowed G Z)
    (nd : L.Nodup) (odd : L.length % 2 = 1)
    (out : leaves L Z m y ∨ (y ∈ L ∧ Z y)) :
    Match G (fun i => i ∈ L ∧ i ≠ y) m := by
  have dom : ∀ i, i ∈ L ∧ i ≠ y → stays W Z i := by
    intro i hi
    refine ⟨inc hi.1,?_⟩
    rcases out with h|h
    · exact exclusion M inc cut allowed nd odd h i hi.1
    · exact fun hz => hi.2 (single_loss allowed inc cut i y ⟨hi.1,hz⟩ h)
  apply restrict M dom
  intro i hi
  have hs := dom i hi
  have he : m i ∈ L := by
    apply Classical.byContradiction
    intro hn
    have q : leaves L Z m i := ⟨hi.1,hs.2,hn⟩
    rcases out with h|h
    · exact hi.2 (single_exit M inc cut i y q h)
    · exact exclusion M inc cut allowed nd odd q y h.1 h.2
  refine ⟨he,?_⟩
  intro e
  rcases out with h|h
  · exact h.2.2 (by rw [←e,M.inv i hs]; exact hi.1)
  · exact (M.maps i hs).2 (e.symm ▸ h.2)

/-- Both old lists are kept, including the entry that may subsequently be
retired. Intervening labels precede the two lists. -/
structure Weave (V : Type) where
  pre : List V
  l : List V
  r : List V
  u : List V
  v : List V
  a : V
  b : V
  flip : Bool

def left (q : Weave V) := q.l ++ [q.a] ++ q.u
def right (q : Weave V) := q.r ++ [q.b] ++ q.v
def pair (q : Weave V) := if q.flip then [q.b,q.a] else [q.a,q.b]
def along (q : Weave V) := q.l ++ q.r ++ pair q ++ (q.u ++ q.v)
def labels (q : Weave V) := q.pre ++ along q

theorem inside (q : Weave V) : (left q).Sublist (along q) ∧ (right q).Sublist (along q) := by
  have pa : [q.a].Sublist (pair q) ∧ [q.b].Sublist (pair q) := by
    unfold pair
    split
    · exact ⟨List.sublist_append_right [q.b] [q.a],List.sublist_append_left [q.b] [q.a]⟩
    · exact ⟨List.sublist_append_left [q.a] [q.b],List.sublist_append_right [q.a] [q.b]⟩
  exact ⟨((List.sublist_append_left q.l q.r).append pa.1).append (List.sublist_append_left _ _),
    ((List.sublist_append_right q.l q.r).append pa.2).append (List.sublist_append_right _ _)⟩

theorem weave (q : Weave V) :
    (left q).Sublist (labels q) ∧ (right q).Sublist (labels q) := by
  have h := List.sublist_append_right q.pre (along q)
  exact ⟨(inside q).1.trans h,(inside q).2.trans h⟩

variable [DecidableEq V]

theorem unique_index (hx : x ∈ L) (hy : y ∈ L) (e : L.idxOf x = L.idxOf y) : x = y := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases h : a = x
    · subst x
      by_cases k : a = y
      · exact k
      · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr k] at e
    · by_cases k : a = y
      · subst y
        simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr h] at e
      · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr k] at e
        exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h))
          ((List.mem_cons.mp hy).resolve_left (Ne.symm k)) e

theorem relative (sub : L.Sublist W) (nd : W.Nodup) (hx : x ∈ L) (hy : y ∈ L) :
    L.idxOf x ≤ L.idxOf y ↔ W.idxOf x ≤ W.idxOf y := by
  induction sub with
  | slnil => contradiction
  | cons a sub ih =>
    have na := (List.nodup_cons.mp nd).1
    have ax : a ≠ x := by intro e; exact na (e.symm ▸ sub.subset hx)
    have ay : a ≠ y := by intro e; exact na (e.symm ▸ sub.subset hy)
    simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr ax,beq_eq_false_iff_ne.mpr ay] using ih (List.nodup_cons.mp nd).2 hx hy
  | cons_cons a sub ih =>
    by_cases ax : a = x
    · subst x; simp
    by_cases ay : a = y
    · subst y; simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr ax]
    simpa [List.idxOf_cons,beq_eq_false_iff_ne.mpr ax,beq_eq_false_iff_ne.mpr ay] using ih (List.nodup_cons.mp nd).2
      ((List.mem_cons.mp hx).resolve_left (Ne.symm ax))
      ((List.mem_cons.mp hy).resolve_left (Ne.symm ay))

theorem successive {pref post : List V} (nd : (pref ++ (a::b::post)).Nodup) :
    (pref ++ (a::b::post)).idxOf a + 1 = (pref ++ (a::b::post)).idxOf b := by
  obtain ⟨_,n,d⟩ := List.nodup_append.mp nd
  have ha : a ∉ pref := fun h => d a h a List.mem_cons_self rfl
  have hb : b ∉ pref := fun h => d b h b (by simp) rfl
  have ne : a ≠ b := fun h => (List.nodup_cons.mp n).1 (by simp [h])
  simp [List.idxOf_append,List.idxOf_cons,ha,hb,beq_eq_false_iff_ne.mpr ne,Nat.add_comm]

variable {q : Weave V}
theorem adjacent (nd : (labels q).Nodup) :
    (labels q).idxOf q.a + 1 = (labels q).idxOf q.b ∨
    (labels q).idxOf q.b + 1 = (labels q).idxOf q.a := by
  have h : labels q = ((q.pre ++ q.l ++ q.r) ++ (pair q ++ (q.u ++ q.v))) := by
    simp [labels,along,List.append_assoc]
  rw [h] at nd ⊢
  unfold pair at nd ⊢
  split
  next hf => rw [if_pos hf] at nd; exact .inr (successive nd)
  next hf => rw [if_neg hf] at nd; exact .inl (successive nd)

theorem before (nd : (labels q).Nodup) (hx : x ∈ right q) (hy : y ∈ q.pre) :
    (labels q).idxOf y < (labels q).idxOf x := by
  have mem := (inside q).2.subset hx
  have dis : x ∉ q.pre := fun h => (List.nodup_append.mp nd).2.2 x h x mem rfl
  have len := List.idxOf_lt_length_iff.mpr hy
  simp only [labels,List.idxOf_append,if_pos hy,if_neg dis]
  omega

omit [DecidableEq V] in
theorem separated (nd : (labels q).Nodup) (ha : x ∈ left q) (hb : y ∈ right q) :
    x ≠ y := by
  have nd' := (List.nodup_append.mp nd).2.1
  unfold left at ha
  unfold right at hb
  simp only [along,pair] at nd'
  cases he : q.flip <;>
    simp only [he,Bool.false_eq_true,↓reduceIte,List.append_assoc,List.cons_append,List.nil_append,
      List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons] at nd' ha hb <;>
    grind

structure Gate (G : Graph V) (W L order : List V) (x : V) (exit : V → Prop) : Prop where
  point : x ∈ L
  inc : L ⊆ W
  order_mem : ∀ y ∈ L, exit y → y ∈ order
  eligible : exit x
  nd : L.Nodup
  odd : L.length % 2 = 1
  cut : OneCut G W L
  br5 : ∀ y ∈ L, exit y → order.idxOf x ≤ order.idxOf y →
    ∀ m, Match G (fun i => i ∈ L ∧ i ≠ y) m → y = x

variable {exit : V → Prop} {ord : List V}

theorem le_port (gate : Gate G W L ord x exit)
    (M : Match G (stays W Z) m) (allow : Allowed G Z) (hp : exit y)
    (event : leaves L Z m y ∨ y ∈ L ∧ Z y) :
    ord.idxOf y ≤ ord.idxOf x := by
  by_cases h : ord.idxOf x ≤ ord.idxOf y
  · have hy := event.elim (fun e => e.1) (fun e => e.1)
    have unique := gate.br5 y hy hp h m
      (strip M gate.inc gate.cut allow gate.nd gate.odd event)
    rw [unique]; exact Nat.le_refl _
  · omega

/-- A full branch starts with I(a). If the last block R on the other side
meets t it belongs to its first unit as well. In that case the old labels
and all units chosen earlier lie in pre. No condition on the mate map. -/
structure Fork (G : Graph V) (W L R : List V) (q : Weave V) (t x : V)
    (exitA exitX boundary : V → Prop) : Prop where
  fresh : t ∈ W
  outsideA : t ∉ L
  outsideX : t ∉ R
  notEligible : ¬ boundary t
  distinct : W.Nodup
  odd : W.length % 2 = 1
  ordered : (labels q).Nodup
  first : Gate G W L (left q) q.a exitA
  last : Gate G W R (right q) x exitX
  inheritA : ∀ z ∈ L, boundary z → exitA z
  fromTip : ∀ y ∈ W, G.edge t y →
    (y ∈ L ∧ exitA y ∧ (left q).idxOf q.a ≤ (left q).idxOf y) ∨
    (y ∈ R ∧ exitX y ∧ (right q).idxOf q.b ≤ (right q).idxOf y ∧
      (∀ z ∈ W, boundary z → z ∈ q.pre ∨ z ∈ L ∨ z ∈ R))

structure Test (G : Graph V) (W : List V) (q : Weave V)
    (x g : V) (boundary Z : V → Prop) : Prop where
  chosen : g = q.a ∨ g = q.b
  removed : ¬ boundary g
  target : boundary x
  loss : ∀ i, Z i → i ∈ W ∧ boundary i ∧ (labels q).idxOf x ≤ (labels q).idxOf i
  quota : Allowed G Z

variable {R : List V} {exitA exitX boundary : V → Prop}

theorem pending (M : Match G (stays W Z) m) (nd : W.Nodup)
    (odd : W.length % 2 = 1) : ∃ z ∈ W, Z z := by
  apply Classical.byContradiction
  intro h
  have live : ∀ i ∈ W, stays W Z i :=
    fun i hi => ⟨hi,fun hz => h ⟨i,hi,hz⟩⟩
  have parity := even M nd live (fun i hi => (M.maps i (live i hi)).1)
  omega

omit [DecidableEq V] in
theorem tip_leaves (M : Match G (stays W Z) m) (ht : stays W Z t) (hm : m t ∈ L)
    (hn : t ∉ L) : leaves L Z m (m t) :=
  ⟨hm,(M.maps t ht).2,by rw [M.inv t ht]; exact hn⟩

theorem no_back (f : Fork G W L R q t x exitA exitX boundary)
    (test : Test G W q x g boundary Z) (M : Match G (stays W Z) m)
    (ht : stays W Z t) (hm : m t ∈ R) (hy : exitX (m t))
    (fromB : (right q).idxOf q.b ≤ (right q).idxOf (m t))
    (earlier : ∀ z ∈ W, boundary z → z ∈ q.pre ∨ z ∈ L ∨ z ∈ R) : False := by
  have out := tip_leaves M ht hm f.outsideX
  have orderX := f.last.order_mem x f.last.point f.last.eligible
  have orderY := f.last.order_mem (m t) hm hy
  have yx := le_port f.last M test.quota hy (.inl out)
  obtain ⟨z,wz,lost⟩ := pending M f.distinct f.odd
  obtain ⟨-,eligible,xz⟩ := test.loss z lost
  have za : z ∈ L := by
    rcases earlier z wz eligible with h | h | h
    · have := before f.ordered orderX h
      omega
    · exact h
    · exact False.elim (exclusion M f.last.inc f.last.cut test.quota
        f.last.nd f.last.odd out z h lost)
  have ex := f.inheritA z za eligible
  have orderZ := f.first.order_mem z za ex
  have zx := separated f.ordered orderZ orderX
  have ra := (weave q).1
  have rb := (weave q).2
  have memA : q.a ∈ left q := by simp [left]
  have memB : q.b ∈ right q := by simp [right]
  have h₁ := (relative rb f.ordered memB orderY).mp fromB
  have h₂ := (relative rb f.ordered orderY orderX).mp yx
  have h₃ := (relative ra f.ordered orderZ memA).mp
    (le_port f.first M test.quota ex (.inr ⟨za,lost⟩))
  have hx : x ≠ g := fun h => test.removed (h ▸ test.target)
  have hz : z ≠ g := fun h => test.removed (h ▸ eligible)
  have hg : g ∈ labels q := test.chosen.elim
    (fun e => e.symm ▸ ra.subset memA) (fun e => e.symm ▸ rb.subset memB)
  have mx := rb.subset orderX
  have mz := ra.subset orderZ
  have nx : (labels q).idxOf x ≠ (labels q).idxOf g :=
    fun h => hx (unique_index mx hg h)
  have nz : (labels q).idxOf z ≠ (labels q).idxOf g :=
    fun h => hz (unique_index mz hg h)
  have ne : (labels q).idxOf z ≠ (labels q).idxOf x :=
    fun h => zx (unique_index mz mx h)
  have near := adjacent f.ordered
  rcases test.chosen with sel|sel <;> subst g <;> omega

/-- No unmatched first edge, for either branch order and either retired
entry. The argument never assumes that a nonempty deletion set exists. -/
theorem case_one_a (f : Fork G W L R q t x exitA exitX boundary)
    (test : Test G W q x g boundary Z) (M : Match G (stays W Z) m) :
    m t = q.a ∧ m q.a = t ∧ (∀ i ∈ L, ¬Z i) ∧
    Match G (fun i => i ∈ L ∧ i ≠ q.a) m := by
  have ht : stays W Z t := ⟨f.fresh,fun h => f.notEligible (test.loss t h).2.1⟩
  rcases f.fromTip _ (M.maps t ht).1 (M.edge t ht) with ⟨hm,hy,lo⟩|⟨hm,hy,lo,h⟩
  · have out := tip_leaves M ht hm f.outsideA
    have sub := strip M f.first.inc f.first.cut test.quota f.first.nd f.first.odd (.inl out)
    have eq := f.first.br5 (m t) hm hy lo m sub
    exact ⟨eq,eq ▸ M.inv t ht,
      exclusion M f.first.inc f.first.cut test.quota f.first.nd f.first.odd out,
      eq ▸ sub⟩
  · exact False.elim (no_back f test M ht hm hy lo h)

/-- When no later eligible deletion lies in an intermediate block,
Case 1a suffices for the whole BR5 conclusion. -/
theorem two_gates (f : Fork G W L R q t x exitA exitX boundary)
    (test : Test G W q x g boundary Z) (M : Match G (stays W Z) m)
    (old : ∀ z ∈ W, boundary z → z ∈ q.pre ∨ z ∈ L ∨ z ∈ R)
    (inheritX : ∀ z ∈ R, boundary z → exitX z) :
    ∀ i, Z i ↔ i = x := by
  have out := (case_one_a f test M).2.2.1
  have orderX := f.last.order_mem x f.last.point f.last.eligible
  have one : ∀ z, Z z → z = x := by
    intro z hz
    obtain ⟨w,eligible,rank⟩ := test.loss z hz
    rcases old z w eligible with h|h|h
    · have := before f.ordered orderX h; omega
    · exact False.elim (out z h hz)
    · have ez := inheritX z h eligible
      have orderZ := f.last.order_mem z h ez
      have near := (relative (weave q).2 f.ordered orderX orderZ).mpr rank
      exact f.last.br5 z h ez near m
        (strip M f.last.inc f.last.cut test.quota f.last.nd f.last.odd (.inr ⟨h,hz⟩))
  obtain ⟨v,_,hv⟩ := pending M f.distinct f.odd
  exact fun i => ⟨one i,fun e => (e.trans (one v hv).symm).symm ▸ hv⟩

def Unique (G : Graph V) (s : V → Prop) :=
  ∃ m, Match G s m ∧ ∀ n, Match G s n → ∀ i, s i → n i = m i

def Nest (G : Graph V) :=
  ∀ c d, G.pos c → G.pos d →
    (∀ i, c i → d i) ∨ (∀ i, d i → c i) ∨ ∀ i, c i → ¬d i

/-- Recombining matchings at a cut cannot introduce a second crossing
of a different positive cut in a laminar family. -/
def Compatible (G : Graph V) (s p : V → Prop) :=
  ∀ c, G.pos c → (∀ i j, s i → s j → c i → c j) ∨ (∀ i j, p i → p j → c i → c j)

omit [DecidableEq V] in
theorem compatible (nest : Nest G) (cut : OneCut G W L)
    (s p : V → Prop) (inL : ∀ i, s i → i ∈ L)
    (inP : ∀ i, p i → i ∈ W ∧ i ∉ L)
    (inc : L ⊆ W) : Compatible G s p := by
  intro c hc
  rcases cut with few|⟨d,hd,h⟩
  · exact .inl (fun i j hi hj he => few i j (inL _ hi) (inL _ hj) ▸ he)
  rcases nest c d hc hd with hcd|hdc|dis
  · right
    exact fun i _ hi _ hci =>
      False.elim ((inP _ hi).2 ((h i (inP _ hi).1).mp (hcd i hci)))
  · left
    exact fun _ j _ hj _ => hdc j ((h j (inc (inL _ hj))).mpr (inL _ hj))
  · left
    exact fun i _ hi _ hci =>
      False.elim (dis i hci ((h _ (inc (inL _ hi))).mpr (inL _ hi)))

omit [DecidableEq V] in
theorem combine {s p : V → Prop} (dis : ∀ i, s i → ¬p i)
    (union : ∀ i, live i ↔ s i ∨ p i) (comp : Compatible G s p)
    (part : ∀ m, Match G live m → Match G s m ∧ Match G p m)
    (us : Unique G s) (up : Unique G p) : Unique G live := by
  classical
  obtain ⟨f,hs,ds⟩ := us
  obtain ⟨j,hp,dp⟩ := up
  let w := fun i => if s i then f i else j i
  have asS : ∀ i, s i → w i = f i := fun _ hi => if_pos hi
  have asP : ∀ i, p i → w i = j i := fun i hi => if_neg (fun h => dis i h hi)
  refine ⟨w,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    apply (union _).mpr
    rcases (union i).mp hi with h|h
    · rw [asS i h]; exact .inl (hs.maps i h)
    · rw [asP i h]; exact .inr (hp.maps i h)
  · intro i hi
    rcases (union i).mp hi with h|h
    · rw [asS i h,asS _ (hs.maps i h),hs.inv i h]
    · rw [asP i h,asP _ (hp.maps i h),hp.inv i h]
  · intro i hi
    rcases (union i).mp hi with h|h
    · rw [asS i h]; exact hs.non i h
    · rw [asP i h]; exact hp.non i h
  · intro i hi
    rcases (union i).mp hi with h|h
    · rw [asS i h]; exact hs.edge i h
    · rw [asP i h]; exact hp.edge i h
  · intro c hc u v hu hv
    rcases comp c hc with fixed|fixed
    · have only : ∀ i, live i ∧ c i ∧ ¬ c (w i) → p i ∧ c i ∧ ¬ c (j i) := by
        intro i hi
        rcases (union _).mp hi.1 with h|h
        · exact False.elim (hi.2.2 (by rw [asS i h]; exact fixed i _ h (hs.maps i h) hi.2.1))
        · exact ⟨h,hi.2.1,by rw [←asP i h]; exact hi.2.2⟩
      exact hp.tight c hc u v (only u hu) (only v hv)
    · have only : ∀ i, live i ∧ c i ∧ ¬ c (w i) → s i ∧ c i ∧ ¬ c (f i) := by
        intro i hi
        rcases (union _).mp hi.1 with h|h
        · exact ⟨h,hi.2.1,by rw [←asS i h]; exact hi.2.2⟩
        · exact False.elim (hi.2.2 (by rw [asP i h]; exact fixed i _ h (hp.maps i h) hi.2.1))
      exact hs.tight c hc u v (only u hu) (only v hv)
  · intro n ok i hi
    rcases (union i).mp hi with h|h
    · rw [asS i h]; exact ds _ (part n ok).1 i h
    · rw [asP i h]; exact dp _ (part n ok).2 i h

omit [DecidableEq V] in
theorem complement {s p : V → Prop} (M : Match G live m)
    (block : Match G s m) (dis : ∀ i, s i → ¬p i)
    (union : ∀ i, live i ↔ s i ∨ p i) : Match G p m := by
  have inc : ∀ i, p i → live i := fun i hi => (union i).mpr (.inr hi)
  apply restrict M inc
  intro i hi
  have hx := inc i hi
  apply ((union _).mp (M.maps i hx)).resolve_left
  intro h
  exact dis i (by rw [←M.inv i hx]; exact block.maps _ h) hi

/-- BR4 for the last I-block of the reversed suffix. This applies even
if x itself is retired and no longer lies on the new external boundary. -/
theorem br4 (nest : Nest G) (inc : R ⊆ W) (hx : x ∈ R)
    (cut : OneCut G W R) (nd : R.Nodup) (odd : R.length % 2 = 1)
    (tail : Unique G (fun i => i ∈ R ∧ i ≠ x))
    (core : Unique G (fun i => i ∈ W ∧ i ∉ R)) :
    Unique G (fun i => i ∈ W ∧ i ≠ x) := by
  let S := fun i => i ∈ R ∧ i ≠ x
  let P := fun i => i ∈ W ∧ i ∉ R
  have dis : ∀ i, S i → ¬P i := fun _ h k => k.2 h.1
  have union : ∀ i, (i ∈ W ∧ i ≠ x) ↔ S i ∨ P i := by
    intro i
    by_cases h : i ∈ R
    · simp [S,P,h,inc h]
    · have ne : i ≠ x := fun e => h (e.symm ▸ hx)
      simp [S,P,h,ne]
  have comp := compatible nest cut S P (fun _ h => h.1) (fun _ h => h) inc
  apply combine dis union comp _ tail core
  intro m M
  have allow : Allowed G (fun i => i = x) := fun _ _ _ _ a b => a.2.trans b.2.symm
  have blk := strip (W:=W) (Z:=fun i => i = x) M inc cut allow nd odd (.inr ⟨hx,rfl⟩)
  exact ⟨blk,complement M blk dis union⟩

#print axioms restrict
#print axioms even
#print axioms single_exit
#print axioms single_loss
#print axioms exclusion
#print axioms strip
#print axioms inside
#print axioms weave
#print axioms unique_index
#print axioms relative
#print axioms successive
#print axioms adjacent
#print axioms before
#print axioms separated
#print axioms le_port
#print axioms pending
#print axioms tip_leaves
#print axioms no_back
#print axioms case_one_a
#print axioms two_gates
#print axioms compatible
#print axioms combine
#print axioms complement
#print axioms br4
end ParityBR
