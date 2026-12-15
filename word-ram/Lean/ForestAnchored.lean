import ForestHit

/-!
A conditional price invariant with *all* sender addresses present.
The transported price on an old sender is current height plus elapsed
time. This quantity does not change in a price update; only a new
leaf's local difference has to be verified at an attachment.
-/
namespace ForestLine.Post
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport ForestLine.Executable
variable {F P : Type} {u : Input F P}
  [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z} {q : Post w} {x y g a b : Nat}
  {S : Nat → Prop} {L : List Nat} {h h' : Nat → Lex P}

structure Anchored (q : Post w) (S : Nat → Prop) (L : List Nat) (h : Nat → Lex P) where
  V : Type
  K : Type
  tree : Forest V K Nat
  addr : V → Nat
  prices : tree.Step sc (fun i => h (addr i)) (-z.time.aux)
  slots : tree.ls = ids u
  visible : ∀ x, S x → ∃ v, addr v = x
  all : ∀ v, S (addr v)
  classed : ∀ v w, tree.unit v = tree.unit w → q.same (addr v) (addr w)
  nodup : L.Nodup
  neutral : ∀ k ∈ L, k ∈ ids u ∧ source t.B k = false ∧ ∀ j, ¬tree.owns j k

namespace Anchored

noncomputable def seed (q : Post w) : Anchored q q.initial (idle u t z) z.h where
  V := q.beginScan.V
  K := q.beginScan.K
  tree := q.beginScan.tree
  addr := q.beginScan.addr
  prices := q.beginScan.watch.step
  slots := q.beginScan.slots
  visible := q.beginScan.visible
  all := by
    rintro (i|i)
    · exact .inr i.val.property
    · exact .inl i.property
  classed := q.beginScan.classed
  nodup := q.beginScan.nodup
  neutral := q.beginScan.neutral

theorem move (m : Anchored q S L h) (eq : ∀ x, S x → h x = h' x) :
    Nonempty (Anchored q S L h') := by
  have e : (fun v => h' (m.addr v)) = (fun v => h (m.addr v)) :=
    funext (fun v => (eq _ (m.all v)).symm)
  exact ⟨m.V,m.K,m.tree,m.addr,by rw [e]; exact m.prices,
    m.slots,m.visible,m.all,m.classed,m.nodup,m.neutral⟩

theorem extend (m : Anchored q S L h) (sx : S x) (hg : g/2 ∈ L)
    (edge : h (mate g) - h x = z.h (mate g) - -z.h g) :
    Nonempty (Anchored q (fun y => S y ∨ y = mate g) (L.erase (g/2)) h) := by
  obtain ⟨v,hv⟩ := m.visible x sx
  obtain ⟨mem,norm,off⟩ := m.neutral _ hg
  obtain ⟨n,hn,pay,eq⟩ := leafData w m.slots g mem norm
  have dis (j : m.K) : Apart (m.tree.owns j) (fun i => i = g/2) := by
    intro i own a
    subst i
    exact off j own
  let e := Edit.leaf m.tree m.addr n v dis hn
  have label : n.Price sc h (Edit.base h m.addr (-z.time.aux) (some v)) := by
    intro i hi
    change ParityPriceRead.Enc sc (h i - h (m.addr v)) _
    have old := pay i hi
    rw [hv,(eq i).mp hi,edge]
    rw [(eq i).mp hi] at old
    exact old
  refine ⟨_,_,e.install,Edit.addr m.addr,e.prices m.prices label,m.slots,?_,?_,?_,
    m.nodup.erase _,?_⟩
  · rintro y (hy|hy)
    · obtain ⟨j,hj⟩ := m.visible y hy
      exact ⟨e.lift j,(e.address j).trans hj⟩
    exact ⟨.inr ⟨y,(eq y).mpr hy⟩,rfl⟩
  · rintro (i|i)
    · exact .inl (m.all i.val)
    · exact .inr ((eq _).mp i.property)
  · rintro (i|i) (j|j) h
    · exact m.classed _ _ (congrArg Subtype.val (Option.some.inj h))
    · contradiction
    · contradiction
    exact .inl (congrArg (fun k => k/2) (((eq _).mp i.property).trans ((eq _).mp j.property).symm))
  intro k hk
  obtain ⟨ne,old⟩ := m.nodup.mem_erase_iff.mp hk
  obtain ⟨m₁,m₂,m₃⟩ := m.neutral k old
  refine ⟨m₁,m₂,?_⟩
  rintro (_|j)
  · exact ne
  exact m₃ j.val

theorem first (run : q.Reach S L) : Nonempty (Anchored q S L z.h) := by
  induction run with
  | start => exact ⟨seed q⟩
  | add _ sx hg e ih =>
    obtain ⟨m⟩ := ih
    exact m.extend sx hg (by have := e.2; grind)


theorem distinct (m : Anchored q S L h) (hx : S x) (hy : S y)
    (eq : (h x).aux = (h y).aux) : x = y := by
  obtain ⟨i,rfl⟩ := m.visible x hx
  obtain ⟨j,rfl⟩ := m.visible y hy
  exact congrArg m.addr (ForestSidon.injective m.tree.model
    ((m.tree.data m.prices).singleAux (a:=i) (b:=j) eq))

theorem different (m : Anchored q S L h) {i j : m.V}
    (e : q.between (m.addr i) (m.addr j)) : m.tree.unit i ≠ m.tree.unit j := by
  intro same
  rcases m.classed _ _ same with a|⟨a,b⟩
  · exact e.1 a
  exact e.2 ⟨.inl a,.inl b⟩

theorem pair (m : Anchored q S L h) (hx : S x) (hy : S y)
    (ha : S a) (hb : S b) (l : q.between x y) (r : q.between a b)
    (eq : (h x).aux + (h y).aux = (h a).aux + (h b).aux) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨i,rfl⟩ := m.visible x hx
  obtain ⟨j,rfl⟩ := m.visible y hy
  obtain ⟨i',rfl⟩ := m.visible a ha
  obtain ⟨j',rfl⟩ := m.visible b hb
  have digits := (m.tree.data m.prices).pairAux (a:=i) (b:=j) (c:=i') (e:=j') eq
  rcases ForestSidon.sidon m.tree.model (m.different l) (m.different r) digits with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

#print axioms move
#print axioms extend
#print axioms first
#print axioms distinct
#print axioms different
#print axioms pair
end Anchored
end ForestLine.Post
