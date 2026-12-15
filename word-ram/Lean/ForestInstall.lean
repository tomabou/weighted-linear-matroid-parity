import ForestSplice

/-!
Insert the *constructed* node into a current ForestTransport.Forest.
The operation removes a set of old units, creates one new unit and
rewires the parents of every surviving child by the same sending axis.
Topological order is preserved by giving the new unit level zero or
one more than its parent's level. This includes a fresh discovery
(no units removed). The install conditions contain no post-edit
signature or price equations for surviving senders.
-/
namespace ForestChain
open Lean.Grind ParityCode ParityPrice ParityPriceRead ParityRoute ForestTransport
variable {V K X D P : Type} {s : Forest V K D}
  {axis : V → X} {A : D → Prop} {n : Node X s.ls A}
  {drop : K → Prop} {p : Option V}

def level (s : Forest V K D) (p : Option V) :=
  match p with
  | none => 0
  | some r => s.rank (s.unit r) + 1

/-- A new root either replaces an existing root or joins an external
forest (no unmarked internal root). A normal merge only replaces
units strictly below its parent. -/
structure Edit (s : Forest V K D) (axis : V → X) {A : D → Prop}
    (n : Node X s.ls A) (drop : K → Prop) (p : Option V) : Prop where
  retains : ∀ v, drop (s.unit v) → n.live (axis v)
  disjoint : ∀ k, ¬drop k → Apart (s.owns k) A
  top : ∀ k, drop k → level s p ≤ s.rank k
  roots : p = none → ∀ v, ¬drop (s.unit v) → ¬(∀ i, s.part v i = 0)
  signs : ∀ r, p = some r → ∀ x y, n.live x → n.live y →
    ∀ i, n.tag x i ≠ 0 → n.tag y i ≠ 0 → n.tag x i = n.tag y i

theorem Node.signs {ls : List D} {n : Node X ls A} {σ : D → Int}
    (hn : n.Normal σ) {x y : X} (hx : n.live x) (hy : n.live y)
    (i : D) (nx : n.tag x i ≠ 0) (ny : n.tag y i ≠ 0) :
    n.tag x i = n.tag y i :=
  ((hn x hx).used i nx).2.2.trans ((hn y hy).used i ny).2.2.symm

#print axioms Node.signs

namespace Edit
variable (e : Edit s axis n drop p)

abbrev Key (drop : K → Prop) := Option {k : K // ¬drop k}
abbrev Point (s : Forest V K D) (n : Node X s.ls A) (drop : K → Prop) :=
  Sum {v : V // ¬drop (s.unit v)} {x : X // n.live x}

def addr (axis : V → X) : Point s n drop → X
  | .inl v => axis v.val
  | .inr x => x.val

def owner : Point s n drop → Key drop
  | .inl v => some ⟨s.unit v.val,v.property⟩
  | .inr _ => none

def piece : Point s n drop → D → Int
  | .inl v => s.part v.val
  | .inr x => n.tag x.val

def ranks (s : Forest V K D) (p : Option V) : Key drop → Nat
  | none => level s p
  | some k => s.rank k.val

open Classical in
noncomputable def lift (e : Edit s axis n drop p) (v : V) : Point s n drop :=
  if h : drop (s.unit v) then .inr ⟨axis v,e.retains v h⟩ else .inl ⟨v,h⟩

noncomputable def parent (e : Edit s axis n drop p) : Key drop → Option (Point s n drop)
  | none => p.map e.lift
  | some k => (s.parent k.val).map e.lift

theorem address (v : V) : addr axis (e.lift v) = axis v := by
  rw [lift]; split <;> rfl

theorem lesser (v : V) :
    ranks s p (owner (e.lift v)) ≤ s.rank (s.unit v) := by
  rw [lift]
  split
  next h => exact e.top _ h
  exact Nat.le_refl _

theorem earlier {k : Key drop} {x : Point s n drop} (hp : e.parent k = some x) :
    ranks s p (owner x) < ranks s p k := by
  cases k with
  | none =>
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hp
    apply Nat.lt_of_le_of_lt (e.lesser r)
    rw [ranks,hr,level]
    exact Nat.lt_succ_self _
  | some k =>
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact Nat.lt_of_le_of_lt (e.lesser r) (s.prior _ _ hr)

theorem topLevel {k : Key drop} (hp : e.parent k = none) : ranks s p k = 0 := by
  cases k with
  | none =>
    have a : p = none := Option.map_eq_none_iff.mp hp
    rw [ranks,a,level]
  | some k => exact s.root _ (Option.map_eq_none_iff.mp hp)

def area (s : Forest V K D) (A : D → Prop) : Key drop → D → Prop
  | none => A
  | some k => s.owns k.val

include e in
theorem apart (k l : Key drop) (i : D) (hk : area s A k i) (hl : area s A l i) :
    k = l := by
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some l => exact (e.disjoint _ l.property i hl hk).elim
  | some k =>
    cases l with
    | none => exact (e.disjoint _ k.property i hk hl).elim
    | some l => exact congrArg some (Subtype.ext (s.apart _ _ i hk hl))

theorem separate (x y : Point s n drop) (eq : owner x = owner y)
    (tags : ∀ i, piece x i = piece y i) : x = y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have u : s.unit x.val = s.unit y.val :=
        congrArg Subtype.val (Option.some.inj eq)
      exact congrArg Sum.inl (Subtype.ext (s.separate _ _ u tags))
    | inr => contradiction
  | inr x =>
    cases y with
    | inl => contradiction
    | inr y => exact congrArg Sum.inr (Subtype.ext (n.sep _ _ x.property y.property tags))

theorem unmarked (x : Point s n drop) (hz : ∀ i, piece x i = 0) :
    e.parent (owner x) = none ∧ ∀ y : Point s n drop,
      e.parent (owner y) = none → owner y = owner x := by
  cases x with
  | inr x =>
    obtain ⟨i,hi⟩ := (n.good _ x.property).live
    exact (hi (hz i)).elim
  | inl x =>
    obtain ⟨root,only⟩ := s.empty x.val hz
    refine ⟨?_,?_⟩
    · simp only [owner,parent,root,Option.map_none]
    rintro (y|y) h
    · exact congrArg some (Subtype.ext (only y.val (Option.map_eq_none_iff.mp h)))
    exact (e.roots (Option.map_eq_none_iff.mp h) _ x.property hz).elim

include e in
theorem agree (x y : Point s n drop) (eq : owner x = owner y)
    (pos : 0 < ranks s p (owner x)) (i : D) (nx : piece x i ≠ 0) (ny : piece y i ≠ 0) :
    piece x i = piece y i := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have u : s.unit x.val = s.unit y.val :=
        congrArg Subtype.val (Option.some.inj eq)
      exact s.agree _ _ u pos _ nx ny
    | inr => contradiction
  | inr x =>
    cases y with
    | inl => contradiction
    | inr y =>
      cases hp : p with
      | none => simp [owner,ranks,level,hp] at pos
      | some r => exact e.signs r hp _ _ x.property y.property i nx ny

noncomputable def install (e : Edit s axis n drop p) :
    Forest (Point s n drop) (Key drop) D where
  unit := owner
  rank := ranks s p
  parent := e.parent
  root := fun _ => e.topLevel
  prior := fun _ _ => e.earlier
  owns := area s A
  apart := e.apart
  ls := s.ls
  part := piece
  used := by
    rintro (v|x) i nz
    · exact s.used _ i nz
    have he := (n.good _ x.property).used i nz
    exact ⟨he.1,he.2.1⟩
  small := by
    rintro (v|x)
    · exact s.small _
    exact (n.good _ x.property).small
  separate := separate
  empty := e.unmarked
  agree := e.agree

variable [IntModule P] [LE P] {sc : Scalars P} {h : X → Lex P} {offset : P}

def base (h : X → Lex P) (axis : V → X) (offset : P) : Option V → Lex P
  | none => ⟨0,offset⟩
  | some r => h (axis r)

theorem stepBase (s : Forest V K D) (axis : V → X) (h : X → Lex P) :
    s.Step sc (fun v => h (axis v)) offset ↔
    ∀ v, Enc sc (h (axis v) - base h axis offset (s.parent (s.unit v)))
      (code (s.part v) s.ls) := by
  unfold Forest.Step
  apply forall_congr'
  intro v
  cases s.parent (s.unit v) <;> rfl

omit [LE P] in
theorem priorBase (q : Option V) : base h (addr axis) offset (q.map e.lift) =
    base h axis offset q := by
  cases q with
  | none => rfl
  | some r => exact congrArg h (e.address r)

theorem prices (old : s.Step sc (fun v => h (axis v)) offset)
    (fresh : n.Price sc h (base h axis offset p)) :
    e.install.Step sc (fun x => h (addr axis x)) offset := by
  rw [stepBase e.install (addr axis)]
  rintro (v|x)
  · change Enc sc (h (axis v.val) - base h (addr axis) offset
      ((s.parent (s.unit v.val)).map e.lift)) (code (s.part v.val) s.ls)
    rw [e.priorBase]
    exact (stepBase s axis h).mp old v.val
  change Enc sc (h x.val - base h (addr axis) offset (p.map e.lift)) (code (n.tag x.val) s.ls)
  rw [e.priorBase]
  exact fresh _ x.property
#print axioms address
#print axioms lesser
#print axioms earlier
#print axioms topLevel
#print axioms apart
#print axioms separate
#print axioms unmarked
#print axioms agree
#print axioms stepBase
#print axioms priorBase
#print axioms prices

end Edit
end ForestChain
