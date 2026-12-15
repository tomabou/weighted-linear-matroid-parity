import RebuildSlack
/-! Local moves preserve all real prices, DF3, global nonnegativity and
global DF2, as well as every waiting minor. The field is arbitrary. -/
namespace RebuildPrices
open Lean.Grind ParityBud ParityOptimal ParityConnectGate
  RebuildGeometry RebuildMove RebuildSlack
variable {w : World} {H J k l x v : Nat} {xs ks cs : List Nat}

theorem distinctKeys (t : Nat → Nat × Nat)
    (hn : (ends (ks.map t)).Nodup) (hk : k ∈ ks) (hl : l ∈ ks)
    (a : x = (t k).1 ∨ x = (t k).2) (b : x = (t l).1 ∨ x = (t l).2) : k = l := by
  induction ks with
  | nil => contradiction
  | cons j ks ih =>
    change ((t j).1 :: (t j).2 :: ends (ks.map t)).Nodup at hn
    obtain ⟨r,n⟩ := List.nodup_cons.mp hn
    obtain ⟨c,nd⟩ := List.nodup_cons.mp n
    have off : x ∈ ends (ks.map t) → x ≠ (t j).1 ∧ x ≠ (t j).2 := by
      intro m
      exact ⟨fun e => r (List.mem_cons_of_mem _ (e ▸ m)),fun e => c (e ▸ m)⟩
    rcases List.mem_cons.mp hk with rfl|s <;> rcases List.mem_cons.mp hl with rfl|u
    · rfl
    · have no := off (ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem u,b⟩)
      exact False.elim (a.elim no.1 no.2)
    · have no := off (ParityTight.ends_iff.mpr ⟨_,List.mem_map_of_mem s,a⟩)
      exact False.elim (b.elim no.1 no.2)
    exact ih nd s u

theorem owner (hk : k ∈ w.keys) (hl : l ∈ w.keys) (a : slot w k x) (b : slot w l x) :
    k = l :=
  distinctKeys _ (List.nodup_append.mp w.labels).2.1 hk hl a b

variable {P : Type} [IntModule P]

def Paid (w : World) (p : Prices P) :=
  ∀ k ∈ w.keys, p.a (w.t k).1 + p.a (w.t k).2 = p.q k

theorem markPaid {p : Prices P} (paid : Paid w p) (hk : k ∈ w.keys)
    (atK : slot w k x) (δ : P) : Paid w (mark p k x δ) := by
  intro j hj
  have pay := paid j hj
  by_cases same : j = k
  · subst j
    have ne : (w.t k).1 ≠ (w.t k).2 := fun e =>
      (w.own _ hk _ hk).mpr rfl (congrArg (w.S k) e)
    rcases atK with rfl|rfl <;> simp [mark,bump,ne,Ne.symm ne] <;> grind
  have left : (w.t j).1 ≠ x := fun e => same
    (owner hj hk (.inl rfl) (e.symm ▸ atK))
  have right : (w.t j).2 ≠ x := fun e => same
    (owner hj hk (.inr rfl) (e.symm ▸ atK))
  simpa [mark,bump,left,right,same] using pay

theorem raisedPaid {p : Prices P} (paid : Paid w p) (sub : ks ⊆ w.keys)
    (δ : P) : Paid w (raise w δ ks p) := by
  induction ks generalizing p with
  | nil => exact paid
  | cons k ks ih =>
    exact ih (markPaid paid (sub List.mem_cons_self) (budSlot w k) δ)
      (fun _ h => sub (List.mem_cons_of_mem _ h))

theorem newPaid {p : Prices P} (paid : Paid w p) (l : Layer w H ks) (δ : P) :
    Paid w (move w H ks δ p) :=
  raisedPaid (markPaid paid l.root (tipSlot _ _) (-δ)) l.known _

theorem realUnchanged (p : Prices P) (l : Layer w H ks) (δ : P) (vReal : v ∈ ends w.G) :
    (move w H ks δ p).a v = p.a v := by
  have dif (k) (hk : k ∈ w.keys) (i) (hi : slot w k i) : v ≠ i :=
    (List.nodup_append.mp w.labels).2.2 _ vReal _ (slotEnd hk hi)
  have t := dif H l.root _ (tipSlot _ _)
  have b : pop (isBud w v) ks = 0 := by
    apply (ParityTight.zero _).mpr
    intro k hk e
    exact dif k (l.known hk) _ (budSlot _ _) (of_decide_eq_true e)
  have e := newPrice w p δ H ks v
  simp only [isTip,b,t,decide_false,Bool.toNat_false,copies] at e
  grind

theorem raisedCut (w : World) (p : Prices P) (δ : P) (k : Nat) (nd : ks.Nodup) :
    (raise w δ ks p).q k = p.q k + if k ∈ ks then δ else 0 := by
  induction ks generalizing p with
  | nil => simp [raise]; grind
  | cons j js ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp nd
    rw [raise,ih _ n]
    by_cases e : k = j
    · subst j; simp [mark,bump,off]; grind
    simp [mark,bump,e]

theorem newCut (p : Prices P) (l : Layer w H ks) (δ : P) (k : Nat) :
    (move w H ks δ p).q k =
      if k = H then p.q k - δ else if k ∈ ks then p.q k + δ else p.q k := by
  rw [move,raisedCut _ _ _ _ l.nd]
  by_cases e : k = H
  · subst k
    have off : H ∉ ks := fun m => (l.proper H m).1 rfl
    simp [mark,bump,off]; grind
  simp only [mark,bump,e,↓reduceIte]
  split <;> grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem nonnegative (p : Prices P) (l : Layer w H ks) {δ : P}
    (step : 0 ≤ δ) (cap : δ ≤ p.q H) (old : 0 ≤ p.q k) :
    0 ≤ (move w H ks δ p).q k := by
  rw [newCut p l]
  split <;> grind

variable {F : Type} [Field F] {M : Nat → Nat → F}

structure Feasible (w : World) (cs : List Nat) (M : Nat → Nat → F) (p : Prices P) : Prop where
  labels : w.keys ⊆ cs
  nd : cs.Nodup
  support : ∀ i j, M i j ≠ 0 → i ∈ w.panel ∧ j ∈ w.panel
  nonneg : ∀ k ∈ cs, 0 ≤ p.q k
  dual : ∀ i j, M i j ≠ 0 → sep w.S p.q cs i j ≤ p.a i + p.a j
  paid : Paid w p

structure Safe (w : World) (cs : List Nat) (M : Nat → Nat → F)
    (p : Prices P) (H : Nat) (ks : List Nat) (δ : P) : Prop where
  layer : Layer w H ks
  step : 0 ≤ δ
  parent : δ ≤ p.q H
  edge : ∀ i j, M i j ≠ 0 → critical w H ks i j → δ + δ ≤ slack w cs p i j

theorem next {p : Prices P} {δ : P} (valid : Feasible w cs M p) (s : Safe w cs M p H ks δ) :
    Feasible w cs M (move w H ks δ p) := by
  refine ⟨valid.labels,valid.nd, valid.support,?_,?_,newPaid valid.paid s.layer _⟩
  · exact fun k hk => nonnegative p s.layer s.step s.parent (valid.nonneg k hk)
  intro i j e
  obtain ⟨x,y⟩ := valid.support i j e
  exact feasible p s.step s.layer valid.nd valid.labels x y (valid.dual i j e) (s.edge _ _ e)

structure Witness (w : World) (cs : List Nat) (M : Nat → Nat → F)
    (p : Prices P) (J v : Nat) (X Y : List Nat) : Prop where
  foot : Footprint w J v (X++Y)
  det : minor M X Y ≠ 0
  gap : cost w cs (X++Y) p = 0

variable {p : Prices P} {X Y : List Nat} {δ : P}

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem payWitness (valid : Feasible w cs M p) (b : Witness w cs M p J v X Y)
    (l : Layer w H ks) (pend : Pending w H J) :
    Witness w cs M (move w H ks δ p) J v X Y :=
  ⟨b.foot,b.det,(preserve _ _ valid.nd valid.labels b.foot pend l).trans b.gap⟩

/-- Concrete, simultaneous one-step preservation. -/
theorem update (valid : Feasible w cs M p) (s : Safe w cs M p H ks δ) :
    Feasible w cs M (move w H ks δ p) ∧
    (∀ i ∈ ends w.G, (move w H ks δ p).a i = p.a i) ∧
    ∀ J v X Y, Pending w H J → Witness w cs M p J v X Y →
      Witness w cs M (move w H ks δ p) J v X Y :=
  ⟨next valid s,fun _ hi => realUnchanged p s.layer _ hi,
    fun _ _ _ _ pend b => payWitness valid b s.layer pend⟩

#print axioms distinctKeys
#print axioms owner
#print axioms markPaid
#print axioms raisedPaid
#print axioms newPaid
#print axioms realUnchanged
#print axioms raisedCut
#print axioms newCut
#print axioms nonnegative
#print axioms next
#print axioms payWitness
#print axioms update
end RebuildPrices
