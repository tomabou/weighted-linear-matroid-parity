import ParitySenderTrack
import ParityAugment

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The matching theorem on the actual generated paths. At an augmentation
we need only BR4, odd traces, and the local cut dictionary. BR5 is not
required at this interface. It may still be needed at a merge.
-/
namespace ParitySenderPair
open ParitySenderTrack ParityUnits ParityGuard ParityBR ParityBRUnique
variable {V K L P : Type} {g : Frame V K P} {u : Units g L}
  {G : Graph V} {s t v w x y r i j : V} {a b : K} {as bs W J : List V}
  {A : Atlas u G}

structure Port (G : Graph V) (W J : List V) (v : V) : Prop where
  nd : J.Nodup
  odd : J.length % 2 = 1
  child : ParityBRRoute.Child G W J v

theorem block (p : Port G W J v) (inc : J ⊆ W) (mem : v ∈ J) :
    Block G W J v (fun z => z = v) := by
  classical
  refine ⟨mem,inc,p.child.localCut,p.child.odd,p.child.unique,?_⟩
  intro E ok _ m hm
  obtain ⟨z,_,hz⟩ := pending hm p.nd p.odd
  exact fun i => ⟨fun h => (ok i h).2,fun e => ((ok z hz).2.trans e.symm) ▸ hz⟩

/-- The matching assumptions are local to a single old unit.
    In particular the receiver's cut is tested on its own two pieces,
    not on a previously generated global path. -/
structure Local (A : Atlas u G) : Prop where
  confined : ∀ c, G.pos c → ∀ i j, c i → c j → g.block i = g.block j
  out : ∀ v, g.role v = .plus → Port G (A.J v) (A.J v) v
  ins : ∀ w v, g.role w = .plus → u.prev (g.block w) = some v →
    Port G (A.I w ++ A.J w) (A.I w) (A.gate w) ∧ OneCut G (A.I w ++ A.J w) (A.I w)

theorem transport {U : List V} (d : Local A) (t : Port G U J v)
    (inside : ∀ i ∈ J, ∀ j ∈ W, g.block i = g.block j → j ∈ U) : Port G W J v :=
  ⟨t.nd,t.odd,⟨t.child.unique,fun c hc i hi ci j hj cj =>
    t.child.localCut c hc i hi ci j (inside i hi j hj (d.confined c hc i j ci cj)) cj,
      t.child.odd⟩⟩

theorem front (l : Way u v as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
    (d : Local A) (sub : ∀ j ∈ W, j ∈ arm A v as ∨ j ∈ arm A w bs) :
    Port G W (A.J v) v := by
  apply transport d (d.out v (start l))
  intro i hi j hj eq
  have e : g.block j = g.block v := eq.symm.trans ((A.output _ (start l)).2 _ hi).1
  rcases sub _ hj with lj|rj
  · apply (List.mem_append.mp lj).resolve_right
    intro ht
    have := deeper A l ht
    rw [e] at this; omega
  · exact False.elim (away o (home A r p rj) diff e.symm)

theorem second {z : V} (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (t : Way u z as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
    (d : Local A) (sub : ∀ j ∈ W, j ∈ arm A v (z::as) ∨ j ∈ arm A w bs) :
    Port G W (A.I z) (A.gate z) ∧ OneCut G W (A.I z) := by
  have eq (i : V) (hi : i ∈ A.I z) (j : V) (hj : j ∈ W) (h : g.block i = g.block j) :
      j ∈ A.I z ++ A.J z := by
    have f : g.block j = g.block z := h.symm.trans ((A.input z v sz e).2.2 _ hi).1
    rcases sub _ hj with lj|rj
    · rw [arm,tail_step,arm] at lj
      rcases List.mem_append.mp lj with left|right
      · have eq : g.block z = g.block v := f.symm.trans
          ((A.output _ (u.parent _ _ sz e).1).2 j left).1
        have lt := (u.parent _ _ sz e).2
        rw [eq] at lt; omega
      rw [←List.append_assoc] at right
      apply (List.mem_append.mp right).resolve_right
      intro ht
      have := deeper A t ht
      rw [f] at this; omega
    · exact False.elim (away (.up e o) (home A r p rj) diff f.symm)
  obtain ⟨port,small⟩ := d.ins z v sz e
  refine ⟨transport d port eq,?_⟩
  rcases small with one|⟨c,hc,loc⟩
  · exact .inl one
  have m := (A.input z v sz e).1
  have cg := (loc _ (List.mem_append.mpr (.inl m))).mpr m
  exact .inr ⟨c,hc,fun j hj => ⟨fun cj =>
    (loc j (eq _ m j hj (d.confined _ hc _ j cg cj))).mp cj,
    fun h => (loc j (List.mem_append.mpr (.inl h))).mpr h⟩⟩

def both (A : Atlas u G) (v : V) (as : List V) (w : V) (bs : List V) (z : V) :=
  z ∈ arm A v as ∨ z ∈ arm A w bs

theorem swap (h : Unique G (both A v as w bs)) : Unique G (both A w bs v as) :=
  retype (fun _ => or_comm) h

theorem disjoint (l : Way u v as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
    (hi : i ∈ arm A v as) (hj : j ∈ arm A w bs) : g.block i ≠ g.block j :=
  away (home A l o hi) (home A r p hj) diff

theorem distinct (h : Way u v as x) (d : Local A) :
    (arm A v as).Nodup := by
  induction h with
  | @last z sz =>
    simp only [arm,tail,List.flatMap_nil,List.append_nil]
    exact (d.out z sz).nd
  | @next v w ws x sw e t ih =>
    rw [arm,tail_step]
    have sv := (u.parent _ _ sw e).1
    refine List.nodup_append.mpr ⟨(d.out v sv).nd,List.nodup_append.mpr
      ⟨(d.ins w v sw e).1.nd,ih,?_⟩,?_⟩
    · rintro i hi j hj rfl
      have a := (A.input w v sw e).2.2 i hi
      have lt := deeper A t ((List.mem_append.mp hj).resolve_left a.2.1)
      rw [a.1] at lt; omega
    · rintro i hi j hj rfl
      rw [←tail_step] at hj
      have lt := deeper A (.next sw e t) hj
      rw [((A.output _ sv).2 _ hi).1] at lt; omega

variable [DecidableEq K]

theorem center (sv : g.role v = .plus) (sw : g.role w = .plus)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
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
    block (front (.last sv) (.last sw) o p diff d (fun _ h => List.mem_append.mp h)) lh (A.output _ sv).1,
    block (front (.last sw) (.last sv) p o diff.symm d (fun _ h => (List.mem_append.mp h).symm)) rh (A.output _ sw).1,
    .inr (fun _ h => h),fixed,A.rev _ _ fixed,?_⟩
  · intro i; simp only [live,or_false]
  · intro i hi hm
    exact away o p diff (((A.output _ sv).2 i hi).1.symm.trans ((A.output _ sw).2 i hm).1)
  · intro i hi j hj nj edge
    have t : j ∈ arm A w [] := hj.resolve_left (by rw [e]; exact nj)
    have h := first A (.last sv) (.last sw) o p diff fixed hi (.inr t) edge
    have eq := (h.2.resolve_right (by simp)).2
    exact ⟨h.1,fun _ => ⟨eq.symm ▸ (A.output _ sw).1,eq⟩⟩

theorem peel {z : V} (sz : g.role z = .plus) (e : u.prev (g.block z) = some v)
    (t : Way u z as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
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
  obtain ⟨port,sm⟩ := second (W:=W) sz e t r o p diff d (fun _ h => List.mem_append.mp h)
  have gate := A.input z v sz e
  apply extend (v:=v) (s:=A.gate z) (J:=A.J v) (I:=A.I z) (W:=W)
    (ok:=fun i => i = v) (ok':=fun i => i = A.gate z) _ rest
  refine ⟨⟨sub,live,?_,?_,?_⟩,block (front l r o p diff d (fun _ h => List.mem_append.mp h)) lh (A.output _ sv).1,
    block port rh gate.1,.inl sm,gate.2.1,A.rev _ _ gate.2.1,?_⟩
  · exact fun i h j => separate i h i (List.mem_append.mpr (.inl j)) rfl
  · intro i h j
    rcases h with a'|b'
    · exact separate i j i (List.mem_append.mpr (.inr a')) rfl
    · exact disjoint l r o p diff (A:=A) (List.mem_append.mpr (.inl j)) b' rfl
  · intro i h j
    rcases h with a'|b'
    · exact sep i j i a' rfl
    · have m : i ∈ arm A v (z::as) := by
        rw [arm,tail_step]
        exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl j)))
      exact disjoint l r o p diff m b' rfl
  · intro i hi j hj nj edge
    have t' : j ∈ tail A (z::as) ∨ j ∈ arm A w bs :=
      hj.imp_left (fun h => (List.mem_append.mp h).resolve_left nj)
    obtain ⟨eq,k⟩ := first A l r o p diff fixed hi t' edge
    obtain ⟨q,qs,m,g⟩ := k.resolve_left (by simp)
    cases m
    exact ⟨eq,fun _ => ⟨g.symm ▸ gate.1,g⟩⟩

theorem pair (l : Way u v as x) (r : Way u w bs y)
    (o : Root u (g.block v) a) (p : Root u (g.block w) b) (diff : a ≠ b)
    (fixed : G.edge x y) (d : Local A) :
    Unique G (both A v as w bs) := by
  induction l with
  | @last x sx =>
    apply swap
    induction r with
    | last sy => exact center sy sx p o diff.symm (A.rev _ _ fixed) d
    | next sw e t ih =>
      exact peel sw e t (.last sx) p o diff.symm (A.rev _ _ fixed) d
        (ih (.up e p) fixed)
  | next sz e t ih =>
    exact peel sz e t r o p diff fixed d (ih (.up e o) fixed)

def path (A : Atlas u G) (x y : V) := run A x ++ run A y

theorem ap3 (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (fixed : G.edge x y) (d : Local A) :
    (path A x y).Nodup ∧ Unique G (fun i => i ∈ path A x y) := by
  obtain ⟨ol,l⟩ := generated u sx
  obtain ⟨pr,r⟩ := generated u sy
  refine ⟨List.nodup_append.mpr ⟨distinct l d,distinct r d,?_⟩,?_⟩
  · rintro i hi j hj rfl
    exact disjoint l r (.stop ol) (.stop pr) diff (A:=A) hi hj rfl
  · exact retype (fun _ => List.mem_append.symm) (pair l r (.stop ol) (.stop pr)
      diff fixed d)

open Lean.Grind
theorem minor {F Q C : Type} [Field F] [DecidableEq V]
    [IntModule Q] [LE Q] [LT Q] [Std.IsLinearOrder Q] [Std.LawfulOrderLT Q] [OrderedAdd Q]
    {M : V → V → F} {support : V → V → Prop} {X Y : List V}
    (sx : g.role x = .plus) (sy : g.role y = .plus)
    (diff : root u x ≠ root u y) (fixed : G.edge x y) (d : Local A)
    (dual : ParityTight.Dual G support C Q) (e : ParityAugment.Realizes support M X Y)
    (split : (path A x y).Perm (X++Y)) :
    X.length = Y.length ∧ ParityOptimal.minor M X Y ≠ 0 ∧ ParityRank.Free M X Y := by
  obtain ⟨nd,h⟩ := ap3 sx sy diff fixed d
  obtain ⟨m,_,one⟩ := ParityAugment.forced dual e (split.nodup_iff.mp nd)
    (retype (fun _ => split.mem_iff) h)
  obtain ⟨size,nz⟩ := ParityNonzero.regular (split.nodup_iff.mp nd) one
  exact ⟨size,nz,ParityConverse.minor_free _ _ _ nz⟩

#print axioms block
#print axioms transport
#print axioms front
#print axioms second
#print axioms swap
#print axioms disjoint
#print axioms distinct
#print axioms center
#print axioms peel
#print axioms pair
#print axioms ap3
#print axioms minor
end ParitySenderPair
