import ForestPivot

/-!
Semantic re-scan after *the first actual merge*. Every undiscovered
unit is still a singleton line. A step takes any current sender, any
still idle endpoint reached by a tight nonzero entry, and sends the
mate. There is no priority or no-double-contact assumption on a step.
Model is proved for all prefixes of this relation.
-/
namespace ForestLine
open Lean.Grind ParityCode ParityPrice ParityGrowth ParityGrowthSolve
  ForestChain ForestTransport
variable {F P : Type} {u : Input F P}

def mate (x : Nat) := 2*(x/2) + (1 - x%2)
theorem partner (x : Nat) : (mate x)/2 = x/2 ∧ x ≠ mate x := by
  unfold mate; omega

variable [IntModule P] [LE P] [DecidableLE P]
  [Field F] [DecidableEq F] [DecidableEq P]
  [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {t : ParityInit.Table Nat F} {z : Result P}
  {w : Certificate u sc t z}

#print axioms partner

namespace Post
variable (q : Post w) {S : Nat → Prop} {L : List Nat}

def initial (x : Nat) :=
  q.node.live x ∨ (frame u t.B z.h z.forest).role x = .plus

def idle (u : Input F P) (t : ParityInit.Table Nat F) (z : Result P) :=
  (ids u).filter (fun k => decide (source t.B k = false ∧ z.forest.parent k = none))

def same (x y : Nat) := x/2 = y/2 ∨ (q.lines (x/2) ∧ q.lines (y/2))

inductive Reach (q : Post w) : (Nat → Prop) → List Nat → Prop where
  | start : Reach q q.initial (idle u t z)
  | add {S L x g} (sofar : Reach q S L) (sx : S x) (hg : g/2 ∈ L)
      (edge : q.tightEdge x g) :
      Reach q (fun y => S y ∨ y = mate g) (L.erase (g/2))

structure Model (q : Post w) (S : Nat → Prop) (L : List Nat) where
  V : Type
  K : Type
  tree : Forest V K Nat
  addr : V → Nat
  watch : Watch tree addr (mask q.lines) z.x z.y (q.parent.map axis) sc z.h (-z.time.aux)
  slots : tree.ls = ids u
  visible : ∀ x, S x → ∃ v, addr v = x
  classed : ∀ v w, tree.unit v = tree.unit w → q.same (addr v) (addr w)
  nodup : L.Nodup
  neutral : ∀ k ∈ L, k ∈ ids u ∧ source t.B k = false ∧ ∀ j, ¬tree.owns j k

noncomputable def beginScan (q : Post w) : Model q q.initial (idle u t z) where
  V := q.point
  K := Edit.Key q.lines
  tree := q.forest
  addr := q.address
  watch := q.watch
  slots := rfl
  visible := by
    rintro x (hx|hx)
    · exact ⟨.inr ⟨x,hx⟩,rfl⟩
    exact ⟨q.edit.lift ⟨x,hx⟩,q.previous ⟨x,hx⟩⟩
  classed := by
    rintro (x|x) (y|y) h
    · exact .inl (congrArg Subtype.val (Option.some.inj h))
    · contradiction
    · contradiction
    exact .inr ⟨((q.exactLive _).mp x.property).1,((q.exactLive _).mp y.property).1⟩
  nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  neutral := by
    intro k hk
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hk
    obtain ⟨norm,none⟩ := _root_.of_decide_eq_true ok
    refine ⟨mem,norm,?_⟩
    rintro (_|j) own
    · have h := (q.reached k own).2
      grind
    change k = j.val ∧ _ at own
    rw [own.1] at norm none
    exact own.2.elim (by grind) (fun np => np none)

theorem leafData (w : Certificate u sc t z) {ls : List Nat} (eq : ls = ids u)
    (g : Nat) (mem : g/2 ∈ ids u) (norm : source t.B (g/2) = false) :
    ∃ n : Node Nat ls (fun i => i = g/2), n.Normal (coeff t.B) ∧
      n.Price sc z.h (-z.h g) ∧ (∀ x, n.live x ↔ x = mate g) := by
  subst ls
  let n : Node Nat (ids u) (fun i => i = g/2) := {
    live := fun x => x = mate g
    tag := fun _ => digit (g/2) (coeff t.B (g/2))
    good := fun _ _ => (oneGood (B:=t.B) mem).foot
    sep := fun _ _ hx hy _ => hx.trans hy.symm
  }
  refine ⟨n,fun _ _ => oneGood mem,?_,fun _ => Iff.rfl⟩
  intro x hx
  change x = mate g at hx
  subst x
  have same := (partner g).1
  have mem' : mate g/2 ∈ ids u := same.symm ▸ mem
  have norm' : source t.B (mate g/2) = false := same.symm ▸ norm
  have pay := (linePrice w (mem:=mem') (ne:=(partner g).2) same.symm norm').1 _ rfl
  change ParityPriceRead.Enc sc (z.h (mate g) + z.h g)
    (ParityRoute.code (digit (mate g/2) (coeff t.B (mate g/2))) (ids u)) at pay
  rw [same] at pay
  rw [show z.h (mate g) - -z.h g = z.h (mate g) + z.h g by grind]
  exact pay

theorem extend (m : Model q S L) {x g : Nat}
    (sx : S x) (hg : g/2 ∈ L) (edge : q.tightEdge x g) :
    Nonempty (Model q (fun y => S y ∨ y = mate g) (L.erase (g/2))) := by
  obtain ⟨v,hv⟩ := m.visible x sx
  obtain ⟨mem,norm,off⟩ := m.neutral _ hg
  obtain ⟨n,hn,pay,eq⟩ := leafData w m.slots g mem norm
  have dis (j : m.K) : Apart (m.tree.owns j) (fun i => i = g/2) := by
    intro i own h
    subst i
    exact off j own
  let e := Edit.leaf m.tree m.addr n v dis hn
  have guard := m.watch.discover n v g dis hn pay (by rw [hv]; exact edge.2)
  refine ⟨_,_,e.install,Edit.addr m.addr,guard,m.slots,?_,?_,m.nodup.erase _,?_⟩
  · rintro y (hy|hy)
    · obtain ⟨j,hj⟩ := m.visible y hy
      exact ⟨e.lift j,(e.address j).trans hj⟩
    exact ⟨.inr ⟨y,(eq y).mpr hy⟩,rfl⟩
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

theorem model (run : q.Reach S L) : Nonempty (Model q S L) := by
  induction run with
  | start => exact ⟨q.beginScan⟩
  | add _ sx hg e ih =>
    obtain ⟨m⟩ := ih
    exact q.extend m sx hg e
#print axioms leafData
#print axioms extend
#print axioms model

end Post
end ForestLine
