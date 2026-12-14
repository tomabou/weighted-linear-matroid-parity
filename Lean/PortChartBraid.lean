import ParitySenderPair

/-!
# Distinct-block suffixes, not distinct roots

Two truncated arms of a common-root search may terminate on a
collision while still belonging to the very same old tree. Here
we require disjointness *on the two actual suffixes only*. No
root inequality is assumed or concluded.
-/
namespace PortChart.Exit.Branch
open ParitySenderTrack ParitySenderPair ParityGuard ParityUnits ParityBR ParityBRUnique
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {v w x y r i j z : V} {a b : K} {as bs W J : List V} {A : Atlas u G}

def Apart (A : Atlas u G) (v : V) (as : List V) (w : V) (bs : List V) :=
  ∀ i∈arm A v as, ∀ j∈arm A w bs,g.block i≠g.block j

theorem Apart.flip (t : Apart A v as w bs) : Apart A w bs v as :=
  fun _ h _ l => (t _ l _ h).symm

theorem endMem (A : Atlas u G) (l : Way u v as x) : x ∈arm A v as := by
  induction l with
  | last e => exact List.mem_append_left _ (A.output _ e).1
  | next _ _ _ ih =>
    rw [arm,tail_step]
    exact List.mem_append_right _ (List.mem_append_right _ ih)

theorem contained (A : Atlas u G) (v w : V) (as : List V) :
    arm A w as ⊆ arm A v (w::as) := by
  change _ ⊆ A.J v ++ tail A (w::as)
  rw [tail_step]
  exact fun _ h=>List.mem_append_right _ (List.mem_append_right _ h)

theorem Apart.skip (t : Apart A v (z::as) w bs) : Apart A z as w bs :=
  fun _ h => t _ (contained A v z as h)

theorem headPort (l : Way u v as x) (d : Local A)
    (sub : ∀ j∈W, j∈arm A v as ∨ j∈arm A w bs)
    (t : Apart A v as w bs) : Port G W (A.J v) v := by
  apply transport d (d.out v (start l))
  intro i hi j hj eq
  have k := ((A.output _ (start l)).2 i hi).1
  rcases sub _ hj with old|other
  · apply (List.mem_append.mp old).resolve_right
    intro q
    have gt := deeper A l q
    rw [←eq,k] at gt
    exact Nat.lt_irrefl _ gt
  exact False.elim (t _ (List.mem_append_left _ hi) _ other eq)

theorem gatePort (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (l : Way u z as x) (d : Local A)
    (sub : ∀ j∈W, j∈arm A v (z::as) ∨ j∈arm A w bs)
    (t : Apart A v (z::as) w bs) :
    Port G W (A.I z) (A.gate z) ∧ OneCut G W (A.I z) := by
  have same (i : V) (mi : i∈A.I z) (j : V) (mj : j∈W)
      (eq : g.block i=g.block j) : j∈A.I z++A.J z := by
    have k : g.block j=g.block z := eq.symm.trans ((A.input _ _ sz e).2.2 _ mi).1
    rcases sub _ mj with h|other
    · rw [arm,tail_step,arm] at h
      rcases List.mem_append.mp h with left|right
      · have lt := (u.parent _ _ sz e).2
        rw [←k,((A.output _ (u.parent _ _ sz e).1).2 _ left).1] at lt
        exact False.elim (Nat.lt_irrefl _ lt)
      rw [←List.append_assoc] at right
      exact (List.mem_append.mp right).resolve_right (fun q =>
        Nat.lt_irrefl _ (show u.depth (g.block z)<u.depth (g.block z)
          from by have lt:=deeper A l q;rw [k] at lt;exact lt))
    have on : i∈arm A v (z::as) := by
      rw [arm,tail_step]
      exact List.mem_append_right _ (List.mem_append_left _ mi)
    exact False.elim (t i on _ other eq)
  obtain ⟨port,cut⟩ := d.ins z v sz e
  refine ⟨transport d port same,?_⟩
  rcases cut with one|⟨c,hc,inside⟩
  · exact .inl one
  have m := (A.input z v sz e).1
  have cg := (inside _ (List.mem_append_left _ m)).mpr m
  exact .inr ⟨c,hc,fun j hj=>⟨fun cj =>
    (inside j (same _ m j hj (d.confined _ hc _ j cg cj))).mp cj,
    fun h => (inside _ (List.mem_append_left _ h)).mpr h⟩⟩

variable [DecidableEq K]

theorem exits (l : Way u v as x) (hj : j∈tail A as) (si : g.role i=.plus)
    (ne : g.block i≠g.block j) (edge : G.edge i j) :
    g.role j=.plus ∨ i∈arm A v as := by
  induction l with
  | last => simp [tail] at hj
  | next sw e _ ih =>
    rw [tail_step,arm] at hj
    rcases List.mem_append.mp hj with gate|later
    · have eq := (receive A sw e gate si ne edge).1
      subst i
      exact .inr (List.mem_append_left _ (A.output _ si).1)
    rcases List.mem_append.mp later with used|rest
    · exact .inl (((A.output _ sw).2 _ used).2 i ne.symm (A.rev _ _ edge))
    exact (ih rest).imp_right (fun hx=>contained A _ _ _ hx)

theorem gateOrSender (l : Way u v (z::as) x) (mi : i∈A.J v)
    (mj : j∈tail A (z::as)) (edge : G.edge i j) :
    (g.role i=.plus ∧ g.role j=.plus ∧ g.block i≠g.block j) ∨
      (i=v ∧ j=A.gate z) := by
  obtain ⟨bi,send⟩ := (A.output v (start l)).2 i mi
  have hj := deeper A l mj
  have ne : g.block i≠g.block j := fun e=>
    Nat.lt_irrefl _ (by rw [←e,bi] at hj;exact hj)
  have si := send j ne edge
  obtain ⟨first,path⟩ := generated u (start l)
  rcases target A l (endRoot path (.stop first)) mj si ne edge with sj|⟨_,_,h⟩
  · exact Or.inl ⟨si,sj,ne⟩
  obtain ⟨eq,z',zs,hh,q⟩ := h (by rw [bi])
  cases hh
  exact Or.inr ⟨eq,q⟩

theorem initial (l : Way u v (z::as) x) (r : Way u w bs y)
    (t : Apart A v (z::as) w bs) (fixed : G.edge x y)
    (mi : i∈A.J v) (mj : j∈tail A (z::as) ∨ j∈arm A w bs) (edge : G.edge i j) :
    i=v ∧ j=A.gate z := by
  have sx := finish l
  have sy := finish r
  have ym := endMem A r
  have xm := endMem A l
  have diff := t x xm y ym
  have hi : i∈arm A v (z::as) := List.mem_append_left _ mi
  rcases mj with a|b
  · rcases gateOrSender l mi a edge with ⟨si,sj,no⟩|done
    · rcases collision A si sj sx sy no diff edge fixed with h|h
      · exact False.elim (t j (List.mem_append_right _ a) y ym (congrArg _ h.2))
      exact False.elim (t i hi y ym (congrArg _ h.1))
    exact done
  have ne := t i hi j b
  obtain ⟨bi,allowed⟩ := (A.output _ (start l)).2 _ mi
  have si := allowed j ne edge
  have sj : g.role j=.plus := by
    rcases List.mem_append.mp b with out|rest
    · exact ((A.output _ (start r)).2 _ out).2 i ne.symm (A.rev _ _ edge)
    exact (exits r rest si ne edge).resolve_right (fun q=>t i hi i q rfl)
  rcases collision A si sj sx sy ne diff edge fixed with h|h
  · have bad := (higher l).2 (by rw [←bi,h.1])
    cases bad.1
  exact False.elim (t i hi y ym (congrArg _ h.1))

theorem center (sv : g.role v = .plus) (sw : g.role w = .plus)
    (apart : Apart A v [] w [])
    (fixed : G.edge v w) (d : Local A) :
    Unique G (both A v [] w []) := by
  let W := arm A v [] ++ arm A w []
  have sub (i : V) : both A v [] w [] i → i ∈ W := List.mem_append.mpr
  have e (z : V) : arm A z [] = A.J z := by simp [arm,tail]
  have live (z : V) : both A v [] w [] z ↔ z ∈ A.J v ∨ z ∈ A.J w := by simp [both,e]
  have lh : A.J v ⊆ W := fun z h => sub z ((live _).mpr (.inl h))
  have rh : A.J w ⊆ W := fun z h => sub z ((live _).mpr (.inr h))
  apply extend (v:=v) (s:=w) (J:=A.J v) (I:=A.J w) (W:=W)
    (ok:=fun i => i = v) (ok':=fun i => i = w) _ (empty G)
  refine ⟨⟨sub,?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩,
    block (headPort (.last sv) d (fun _ h=>List.mem_append.mp h) apart) lh (A.output _ sv).1,
    block (headPort (.last sw) d (fun _ h=>(List.mem_append.mp h).symm) apart.flip) rh (A.output _ sw).1,
    .inr (fun _ h => h),fixed,A.rev _ _ fixed,?_⟩
  · intro i; simp only [live,or_false]
  · intro i hi hm
    exact apart _ (List.mem_append_left _ hi) _ (List.mem_append_left _ hm) rfl
  · intro i hi j hj nj edge
    have t : j ∈ arm A w [] := hj.resolve_left (by rw [e]; exact nj)
    have near := apart i (List.mem_append_left _ hi) j t
    have sj := ((A.output _ sw).2 j ((e _ ▸ t) : j∈A.J w)).2 i near.symm (A.rev _ _ edge)
    have si := ((A.output _ sv).2 i hi).2 j near edge
    have ne := apart _ (endMem A (.last sv)) _ (endMem A (.last sw))
    rcases collision A si sj sv sw near ne edge fixed with h|h
    · exact ⟨h.1,fun _ => ⟨h.2.symm ▸ (A.output _ sw).1,h.2⟩⟩
    exact False.elim (apart _ (List.mem_append_left _ hi) _ (endMem A (.last sw)) (congrArg _ h.1))

theorem peel {z : V} (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (t : Way u z as x) (r : Way u w bs y)
    (apart : Apart A v (z::as) w bs)
    (fixed : G.edge x y) (d : Local A)
    (rest : Unique G (both A z as w bs)) :
    Unique G (both A v (z::as) w bs) := by
  let W := arm A v (z::as) ++ arm A w bs
  have sub (i : V) : both A v (z::as) w bs i → i ∈ W := List.mem_append.mpr
  have l := Way.next sz e t
  have sv := start l
  have live (i : V) :
      both A v (z::as) w bs i ↔ i ∈ A.J v ∨ i ∈ A.I z ∨ both A z as w bs i := by
    unfold both
    rw [arm,tail_step]
    simp only [List.mem_append,or_assoc]
  have lh : A.J v ⊆ W := fun i h => sub i ((live _).mpr (.inl h))
  have rh : A.I z ⊆ W := fun i h => sub i ((live _).mpr (.inr (.inl h)))
  have nd := distinct l d
  rw [arm,tail_step] at nd
  obtain ⟨_,n₂,separate⟩ := List.nodup_append.mp nd
  have sep := (List.nodup_append.mp n₂).2.2
  obtain ⟨port,sm⟩ := gatePort (W:=W) sz e t d (fun _ h=>List.mem_append.mp h) apart
  have gate := A.input z v sz e
  apply extend (v:=v) (s:=A.gate z) (J:=A.J v) (I:=A.I z) (W:=W)
    (ok:=fun i => i = v) (ok':=fun i => i = A.gate z) _ rest
  refine ⟨⟨sub,live,?_,?_,?_⟩,block (headPort l d (fun _ h => List.mem_append.mp h) apart) lh (A.output _ sv).1,
    block port rh gate.1,.inl sm,gate.2.1,A.rev _ _ gate.2.1,?_⟩
  · exact fun i h j => separate i h i (List.mem_append.mpr (.inl j)) rfl
  · intro i h j
    rcases h with a'|b'
    · exact separate i j i (List.mem_append.mpr (.inr a')) rfl
    · exact apart _ (List.mem_append.mpr (.inl j)) _ b' rfl
  · intro i h j
    rcases h with a'|b'
    · exact sep i j i a' rfl
    · have m : i ∈ arm A v (z::as) := by
        rw [arm,tail_step]
        exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl j)))
      exact apart _ m _ b' rfl
  · intro i hi j hj nj edge
    have t' : j ∈ tail A (z::as) ∨ j ∈ arm A w bs :=
      hj.imp_left (fun h => (List.mem_append.mp h).resolve_left nj)
    obtain ⟨eq,g⟩ := initial l r apart fixed hi t' edge
    exact ⟨eq,fun _ => ⟨g.symm ▸ gate.1,g⟩⟩

theorem joined (l : Way u v as x) (r : Way u w bs y)
    (apart : Apart A v as w bs)
    (fixed : G.edge x y) (d : Local A) :
    Unique G (both A v as w bs) := by
  induction l with
  | @last x sx =>
    apply swap
    induction r with
    | last sy => exact center sy sx apart.flip (A.rev _ _ fixed) d
    | next sw e t ih =>
      exact peel sw e t (.last sx) apart.flip (A.rev _ _ fixed) d
        (ih apart.flip.skip.flip fixed)
  | next sz e t ih =>
    exact peel sz e t r apart fixed d (ih apart.skip fixed)

omit [DecidableEq K] in
theorem owner (l : Way u v as x) (mi : i∈arm A v as) :
    g.block i∈(v::as).map g.block := by
  induction l with
  | @last s m =>
    have h : i∈A.J s := by simpa only [arm,tail,List.flatMap_nil,List.append_nil] using mi
    exact List.mem_cons.mpr (.inl ((A.output _ m).2 _ h).1)
  | next sw e t ih =>
    rw [arm,tail_step] at mi
    rcases List.mem_append.mp mi with front|more
    · exact List.mem_cons.mpr (.inl ((A.output _ (u.parent _ _ sw e).1).2 _ front).1)
    apply List.mem_cons_of_mem
    rcases List.mem_append.mp more with gate|next
    · exact List.mem_cons.mpr (.inl ((A.input _ _ sw e).2.2 _ gate).1)
    exact ih next

omit [DecidableEq K] in
theorem spans (l : Way u v as x) (r : Way u w bs y)
    (nd : ((v::as).map g.block ++ (w::bs).map g.block).Nodup) :
    Apart A v as w bs :=
  fun _ hi _ hj => (List.nodup_append.mp nd).2.2 _ (owner l hi) _ (owner r hj)

theorem braid (l : Way u v as x) (r : Way u w bs y)
    (nd : ((v::as).map g.block ++ (w::bs).map g.block).Nodup)
    (fixed : G.edge x y) (d : Local A) :
    let M := arm A v as ++ arm A w bs
    M.Nodup ∧ Unique G (fun i=>i∈M) := by
  have t : Apart A v as w bs := spans l r nd
  exact ⟨List.nodup_append.mpr ⟨distinct l d,distinct r d,
    fun _ hi _ hj eq => t _ hi _ hj (congrArg _ eq)⟩,
    retype (fun _=>List.mem_append.symm) (joined l r t fixed d)⟩

#print axioms Apart.flip
#print axioms endMem
#print axioms contained
#print axioms Apart.skip
#print axioms headPort
#print axioms gatePort
#print axioms exits
#print axioms gateOrSender
#print axioms initial
#print axioms center
#print axioms peel
#print axioms joined
#print axioms owner
#print axioms spans
#print axioms braid
end PortChart.Exit.Branch
