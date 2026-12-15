import ParityBRChain
import ParityPD

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
# Unique tight matchings of a peeled pair of routing blocks
Each odd block contributes a perfect matching after dropping its port.
We prove that joining the two ports yields a tight perfect matching and
that every tight perfect matching on the union must use this same link.
-/
namespace ParityBRUnique
open ParityBR ParityBRChain
variable {V : Type} {G : Graph V} {W J I : List V} {v s : V}
  {live rest ok ok' : V → Prop} {m n : V → V}

def holes (J : List V) (x : V) (i : V) := i ∈ J ∧ i ≠ x

/-- The area of every positive cut touching this piece is local to it.
Only cuts through the port need an odd trace for the existence proof. -/
structure Block (G : Graph V) (W J : List V) (v : V) (ok : V → Prop) : Prop where
  mem : v ∈ J
  inc : J ⊆ W
  isolated : ∀ c, G.pos c → ∀ i ∈ J, c i → ∀ y ∈ W, c y → y ∈ J
  odd : ∀ c, G.pos c → c v → ∃ xs : List V,
    xs.Nodup ∧ xs.length % 2 = 1 ∧ ∀ i, i ∈ xs ↔ i ∈ J ∧ c i
  br4 : Unique G (holes J v)
  br5 : Only G J v ok

theorem singleton (G : Graph V) (W : List V) (v : V) (ok : V → Prop)
    (mem : v ∈ W) (iso : ∀ c, G.pos c → c v → ∀ j ∈ W, c j → j = v) :
    Block G W [v] v ok := by
  classical
  have imp : ∀ i, holes [v] v i → False := fun i h => h.2 (List.mem_singleton.mp h.1)
  refine ⟨List.mem_cons_self,by simpa,?_,?_,?_,singleton_only G v ok⟩
  · intro c hc i hi h j hj h'
    obtain rfl := List.mem_singleton.mp hi
    exact List.mem_singleton.mpr (iso c hc h j hj h')
  · intro c _ h
    refine ⟨[v],by simp,rfl,fun i => ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun e => ⟨e,e.symm ▸ h⟩,fun p => p.1⟩
  · refine ⟨id,⟨fun _ hi => hi,fun _ _ => rfl,fun i hi => (imp i hi).elim,
      fun i hi => (imp i hi).elim,?_⟩,fun _ _ i hi => (imp i hi).elim⟩
    exact fun _ _ i _ hi _ => (imp i hi.1).elim

theorem allowed_none (G : Graph V) : Allowed G (fun _ => False) :=
  fun _ _ _ _ hi _ => hi.2.elim

theorem retype {p q : V → Prop} (e : ∀ i, p i ↔ q i) (h : Unique G p) :
    Unique G q := (funext (fun i => propext (e i)) : p = q) ▸ h

/-- An allowed matching cannot leave a positive cut containing the
missing endpoint of the block. This is the parity argument that makes
a new crossing edge compatible with all its nested cuts. -/
theorem sealed_at (B : Block G W J v ok) (M : Match G (holes J v) m)
    {c : V → Prop} (hc : G.pos c) (cv : c v)
    (i : V) (hi : holes J v i) (ci : c i) : c (m i) := by
  classical
  obtain ⟨xs,nd,odd,inside⟩ := B.odd c hc cv
  have sub : xs ⊆ J := fun i h => ((inside i).mp h).1
  have cut : OneCut G J xs := .inr ⟨c,hc,fun j h => by simp [inside j,h]⟩
  have allow : Allowed G (fun i => i = v) := fun _ _ _ _ a b => a.2.trans b.2.symm
  have N := strip (W:=J) (Z:=fun i => i = v) M sub cut allow nd odd
    (.inr ⟨(inside v).mpr ⟨B.mem,cv⟩,rfl⟩)
  exact ((inside _).mp (N.maps i ⟨(inside i).mpr ⟨hi.1,ci⟩,hi.2⟩).1).2

/-- If one crossing of a positive cut occurs in this block, every
crossing of the same cut from the assembled domain belongs to it. -/
theorem crossings (B : Block G W J v ok) (M : Match G (holes J v) m)
    (sub : ∀ i, live i → i ∈ W)
    (agree : ∀ i, holes J v i → n i = m i)
    {c : V → Prop} (hc : G.pos c) {i : V} (h : i ∈ J) (ci : c i) :
    Few (fun x => live x ∧ c x ∧ ¬c (n x)) := by
  have on : ∀ x, live x ∧ c x ∧ ¬c (n x) → x ∈ J :=
    fun x hx => B.isolated c hc i h ci x (sub x hx.1) hx.2.1
  by_cases cv : c v
  · have pivot : ∀ x, live x ∧ c x ∧ ¬c (n x) → x = v := by
      intro x hx
      apply Classical.byContradiction
      intro ne
      have a : holes J v x := ⟨on x hx,ne⟩
      exact hx.2.2 (by rw [agree _ a]; exact sealed_at B M hc cv x a hx.2.1)
    exact fun x y hx hy => (pivot x hx).trans (pivot y hy).symm
  · have localEdge : ∀ x, live x ∧ c x ∧ ¬c (n x) → holes J v x ∧ c x ∧ ¬c (m x) := by
      intro x hx
      have a : holes J v x := ⟨on x hx,fun e => cv (e ▸ hx.2.1)⟩
      exact ⟨a,hx.2.1,by rw [←agree _ a]; exact hx.2.2⟩
    exact fun x y hx hy => M.tight c hc x y (localEdge x hx) (localEdge y hy)

structure Split (W J I : List V) (live rest : V → Prop) : Prop where
  sub : ∀ i, live i → i ∈ W
  parts : ∀ i, live i ↔ i ∈ J ∨ i ∈ I ∨ rest i
  disjoint : ∀ i ∈ J, i ∉ I
  noJ : ∀ i, rest i → i ∉ J
  noI : ∀ i, rest i → i ∉ I

theorem crossing_quota (B : Block G W J v ok) (M : Match G live m)
    (sub : ∀ i, live i → i ∈ W) (on : ∀ i ∈ J, live i) :
    Allowed G (external J m) := by
  intro c hc i j hi hj
  have cross : ∀ y, c y ∧ external J m y → live y ∧ c y ∧ ¬ c (m y) := by
    intro y h
    have hy := on y h.2.1
    exact ⟨hy,h.1,fun h' => h.2.2 (B.isolated c hc y h.2.1 h.1 _ (sub _ (M.maps y hy)) h')⟩
  exact M.tight c hc i j (cross i hi) (cross j hj)

theorem send (B : Block G W J v ok) (M : Match G live m)
    (sub : ∀ i, live i → i ∈ W) (on : ∀ i ∈ J, live i)
    (after : ∀ i, external J m i → ok i) : ∀ i, external J m i ↔ i = v := by
  apply B.br5 (external J m) (fun i h => ⟨h.1,after i h⟩)
    (crossing_quota B M sub on) m
  apply restrict M (fun i h => on i h.1)
  intro i hi
  have a : m i ∈ J := Classical.byContradiction (fun hn => hi.2 ⟨hi.1,hn⟩)
  exact ⟨a,fun e => e.2 (by rw [M.inv i (on i hi.1)]; exact hi.1)⟩

theorem isolate (M : Match G live m) (d : ∀ i ∈ J, live i)
    (eq : ∀ i, external J m i ↔ i = v) : Match G (holes J v) m := by
  apply restrict M (fun i h => d i h.1)
  intro i h
  have a : m i ∈ J := Classical.byContradiction (fun hn => h.2 ((eq i).mp ⟨h.1,hn⟩))
  exact ⟨a,fun e => ((eq _).mpr e).2 (by rw [M.inv i (d i h.1)]; exact h.1)⟩

/-- Center is the case with empty rest. Else the receiving block
is a singleton or the trace of a positive blossom. -/
structure Join (G : Graph V) (W J I : List V) (live rest : V → Prop)
    (v s : V) (ok ok' : V → Prop) : Prop where
  split : Split W J I live rest
  left : Block G W J v ok
  right : Block G W I s ok'
  small : OneCut G W I ∨ (∀ i, ¬rest i)
  link : G.edge v s
  back : G.edge s v
  first : ∀ i ∈ J, ∀ j, live j → j ∉ J → G.edge i j → ok i ∧ (i = v → j ∈ I ∧ ok' j)

variable (P : Join G W J I live rest v s ok ok')
include P

theorem force_pair (M : Match G live m) :
    m v = s ∧ m s = v ∧ Match G (holes J v) m ∧ Match G (holes I s) m ∧ Match G rest m := by
  let d := P.split
  have left : ∀ i ∈ J, live i := fun i hi => (d.parts i).mpr (.inl hi)
  have right : ∀ i ∈ I, live i := fun i hi => (d.parts i).mpr (.inr (.inl hi))
  have pairs : ∀ i, external J m i → ok i ∧ (i = v → m i ∈ I ∧ ok' (m i)) :=
    fun i hi => P.first i hi.1 _ (M.maps i (left i hi.1)) hi.2 (M.edge i (left i hi.1))
  have uniq := send P.left M d.sub left (fun i hi => (pairs i hi).1)
  have out := (uniq v).mpr rfl
  have dest := (pairs v out).2 rfl
  have hv := left v P.left.mem
  have back : m (m v) ∉ I := by rw [M.inv v hv]; exact d.disjoint _ out.1
  have toV : ∀ j, external I m j → j = m v := by
    intro j h
    rcases P.small with sm | last
    · rcases sm with one | ⟨c,hc,loc⟩
      · exact one j _ h.1 dest.1
      · have cross : ∀ i, external I m i → live i ∧ c i ∧ ¬ c (m i) := by
          intro i hi
          have l := right i hi.1
          exact ⟨l,(loc i (d.sub i l)).mpr hi.1,fun ci => hi.2 ((loc _ (d.sub _ (M.maps i l))).mp ci)⟩
        exact M.tight c hc j _ (cross j h) (cross _ ⟨dest.1,back⟩)
    · have l := right j h.1
      have e := (d.parts _).mp (M.maps _ l)
      have mem := e.resolve_right (fun w => w.elim h.2 (last (m j)))
      have eq := (uniq _).mp ⟨mem,by rw [M.inv j l]; exact fun t => d.disjoint j t h.1⟩
      rw [←eq,M.inv j l]
  have uni := send P.right M d.sub right (fun j h => by rw [toV j h]; exact dest.2)
  have vs := (uni _).mp ⟨dest.1,back⟩
  have sv : m s = v := by rw [←vs,M.inv v hv]
  refine ⟨vs,sv,isolate M left uniq,isolate M right uni,?_⟩
  apply restrict M (fun i h => (d.parts _).mpr (.inr (.inr h)))
  intro i hi
  have l := (d.parts i).mpr (.inr (.inr hi))
  have e := (d.parts _).mp (M.maps i l)
  refine (e.resolve_left ?_).resolve_left ?_
  · intro a
    have eq := (uniq _).mp ⟨a,by rw [M.inv i l]; exact d.noJ i hi⟩
    exact d.noI i hi (by rw [←M.inv i l,eq,vs]; exact P.right.mem)
  · intro a
    have eq := (uni _).mp ⟨a,by rw [M.inv i l]; exact d.noI i hi⟩
    exact d.noJ i hi (by rw [←M.inv i l,eq,sv]; exact P.left.mem)

theorem extend (base : Unique G rest) : Unique G live := by
  classical
  obtain ⟨f,hf,uf⟩ := P.left.br4
  obtain ⟨g,hg,ug⟩ := P.right.br4
  obtain ⟨h,hh,uh⟩ := base
  let d := P.split
  let w := fun i => if i ∈ J then (if i = v then s else f i) else
                     if i ∈ I then (if i = s then v else g i) else h i
  have hv : live v := (d.parts _).mpr (.inl P.left.mem)
  have hs : live s := (d.parts _).mpr (.inr (.inl P.right.mem))
  have sv : s ∉ J := fun e => d.disjoint _ e P.right.mem
  have ne : v ≠ s := fun e => sv (e ▸ P.left.mem)
  have ev : w v = s := by simp [w,P.left.mem]
  have es : w s = v := by simp [w,P.right.mem,sv]
  have ef : ∀ i, holes J v i → w i = f i := fun i hi => by simp [w,hi.1,hi.2]
  have eg : ∀ i, holes I s i → w i = g i := by
    intro i hi
    simp [w,show i ∉ J from fun e => d.disjoint _ e hi.1,hi.1,hi.2]
  have eh : ∀ i, rest i → w i = h i := fun i hi => by simp [w,d.noJ i hi,d.noI i hi]
  have parts : ∀ i, live i → i = v ∨ i = s ∨ holes J v i ∨ holes I s i ∨ rest i := by
    intro i hi
    have := (d.parts i).mp hi
    unfold holes
    grind
  have full : ∀ i, live i → live (w i) ∧ w (w i) = i ∧ i ≠ w i ∧ G.edge i (w i) := by
    intro i hi
    rcases parts i hi with e|e|a|a|a
    · subst i; rw [ev]; exact ⟨hs,es,ne,P.link⟩
    · subst i; rw [es]; exact ⟨hv,ev,Ne.symm ne,P.back⟩
    · have b := hf.maps i a
      rw [ef i a,ef _ b]
      exact ⟨(d.parts _).mpr (.inl b.1),hf.inv _ a,hf.non _ a,hf.edge _ a⟩
    · have b := hg.maps i a
      rw [eg i a,eg _ b]
      exact ⟨(d.parts _).mpr (.inr (.inl b.1)),hg.inv _ a,hg.non _ a,hg.edge _ a⟩
    · have b := hh.maps i a
      rw [eh i a,eh _ b]
      exact ⟨(d.parts _).mpr (.inr (.inr b)),hh.inv _ a,hh.non _ a,hh.edge _ a⟩
  refine ⟨w,⟨fun i a => (full i a).1,fun i a => (full i a).2.1,fun i a => (full i a).2.2.1,
    fun i a => (full i a).2.2.2,?_⟩,?_⟩
  · intro c hc i j hi hj
    have t : ∀ i, live i ∧ c i ∧ ¬c (w i) →
        Few (fun z => live z ∧ c z ∧ ¬c (w z)) ∨ (rest i ∧ c i ∧ ¬c (h i)) := by
      intro y hy
      rcases (d.parts _).mp hy.1 with a|b|r
      · exact .inl (crossings P.left hf d.sub ef hc a hy.2.1)
      · exact .inl (crossings P.right hg d.sub eg hc b hy.2.1)
      · exact .inr ⟨r,hy.2.1,by rw [←eh y r]; exact hy.2.2⟩
    rcases t i hi with e|a
    · exact e i j hi hj
    rcases t j hj with e|b
    · exact e i j hi hj
    exact hh.tight c hc i j a b
  · intro n N i hi
    obtain ⟨vs,sv',a,b,l⟩ := force_pair P N
    rcases parts i hi with e|e|p|p|p
    · subst i; exact vs.trans ev.symm
    · subst i; exact sv'.trans es.symm
    · exact (uf n a i p).trans (ef _ p).symm
    · exact (ug n b i p).trans (eg _ p).symm
    · exact (uh n l i p).trans (eh _ p).symm

omit P in
theorem empty (G : Graph V) : Unique G (fun _ => False) := by
  refine ⟨id,⟨fun _ hi => hi,fun _ _ => rfl,fun _ hi => hi.elim,fun _ hi => hi.elim,?_⟩,
    fun _ _ _ hi => hi.elim⟩
  exact fun _ _ _ _ hi _ => hi.1.elim

#print axioms singleton
#print axioms allowed_none
#print axioms retype
#print axioms sealed_at
#print axioms crossings
#print axioms crossing_quota
#print axioms send
#print axioms isolate
#print axioms force_pair
#print axioms extend
#print axioms empty
end ParityBRUnique
