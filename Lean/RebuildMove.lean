import RebuildGeometry

/-!
# Executable local dual move and witness preservation

A layer is the actual post-closure partition, not a certificate that any
chosen update works. No price or parity equation on a witness is built
into a layer. We prove an identity on the gap, with no restriction on
the size of the move. We handle the current parent, strict waiting
ancestors and waiting parents in other branches in one theorem.
-/
namespace RebuildMove
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry

def tip (w : World) (k : Nat) := if w.S k (w.t k).1 then (w.t k).1 else (w.t k).2
def bud (w : World) (k : Nat) := if w.S k (w.t k).1 then (w.t k).2 else (w.t k).1

theorem tipSlot (w : World) (k : Nat) : slot w k (tip w k) := by
  unfold tip slot
  split <;> simp

theorem budSlot (w : World) (k : Nat) : slot w k (bud w k) := by
  unfold bud slot
  split <;> simp

variable {w : World} {H J k v i : Nat} {xs ks cs : List Nat}

theorem sides (hk : k ∈ w.keys) : w.S k (tip w k) = true ∧ w.S k (bud w k) = false := by
  have own := (w.own _ hk _ hk).mpr rfl
  unfold tip bud
  cases x : w.S k (w.t k).1 <;> cases y : w.S k (w.t k).2 <;> simp [x,y] at * <;> grind

theorem slotInside (hk : k ∈ w.keys) (hm : H ∈ w.keys) (ne : k ≠ H)
    (low : Below w.S k H) (e : slot w k i) : w.S H i = true := by
  have own := (w.own _ hk _ hk).mpr rfl
  have same : w.S H (w.t k).1 = w.S H (w.t k).2 :=
    Classical.byContradiction fun h => ne ((w.own _ hm _ hk).mp h).symm
  have l := low (w.t k).1
  have r := low (w.t k).2
  rcases e with rfl|rfl <;>
    cases h₁ : w.S k (w.t k).1 <;> cases h₂ : w.S k (w.t k).2 <;> grind

def belongs (w : World) (i k : Nat) := w.S k i
def isBud (w : World) (i k : Nat) := decide (i = bud w k)
def isTip (w : World) (H i : Nat) := decide (i = tip w H)

/-- Partition by child interiors, their individual buds, and the root tip.
Only live axes, including all old real labels, are constrained. -/
structure Layer (w : World) (H : Nat) (ks : List Nat) : Prop where
  root : H ∈ w.keys
  known : ks ⊆ w.keys
  proper : ∀ k ∈ ks, k ≠ H ∧ Below w.S k H
  nd : ks.Nodup
  partition : ∀ i ∈ w.panel,
    pop (belongs w i) ks + pop (isBud w i) ks + (isTip w H i).toNat = (w.S H i).toNat

/-- The current parent can be equal to or below the waiting parent,
or in a different branch. These are exactly the cases of postorder. -/
def Pending (w : World) (H J : Nat) :=
  Below w.S H J ∨ ∀ i, w.S H i = true → w.S J i = false

theorem countReal (l : Layer w H ks) (hv : v ∈ ends w.G) :
    pop (belongs w v) ks = (w.S H v).toNat := by
  have no (k) (hk : k ∈ w.keys) (i) (hi : slot w k i) : v ≠ i :=
    (List.nodup_append.mp w.labels).2.2 _ hv _ (slotEnd hk hi)
  have t := no H l.root _ (tipSlot _ _)
  have b : pop (isBud w v) ks = 0 := by
    apply (ParityTight.zero _).mpr
    intro k hk e
    exact no k (l.known hk) _ (budSlot _ _) (of_decide_eq_true e)
  have h := l.partition v (List.mem_append_left _ hv)
  simpa [isTip,t,b] using h

variable {P : Type} [IntModule P]

structure Prices (P : Type) where
  a : Nat → P
  q : Nat → P

def cost (w : World) (cs xs : List Nat) (p : Prices P) :=
  gap w.S cs p.a p.q xs

def bump (a : Nat → P) (i : Nat) (δ : P) (x : Nat) :=
  if x = i then a x + δ else a x

def mark (p : Prices P) (k i : Nat) (δ : P) : Prices P :=
  ⟨bump p.a i δ, bump p.q k δ⟩

def raise (w : World) (δ : P) : List Nat → Prices P → Prices P
  | [], p => p
  | k::ks, p => raise w δ ks (mark p k (bud w k) δ)

def move (w : World) (H : Nat) (ks : List Nat) (δ : P) (p : Prices P) :=
  raise w δ ks (mark p H (tip w H) (-δ))

theorem bumpPrice (a : Nat → P) (δ : P) (i : Nat) (nd : xs.Nodup) :
    price (bump a i δ) xs = price a xs + if i ∈ xs then δ else 0 := by
  induction xs with
  | nil => simp [price]; grind
  | cons x xs ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    change bump a i δ x + price (bump a i δ) xs =
      (a x + price a xs) + if i ∈ x::xs then δ else 0
    rw [ih nd]
    unfold bump
    by_cases e : x = i
    · subst i; simp [notin]; grind
    simp only [List.mem_cons]; grind

theorem bumpFloor (S : Nat → Nat → Bool) (q : Nat → P) (δ : P) (k : Nat) (xs : List Nat)
    (nd : cs.Nodup) :
    floorCost S (bump q k δ) cs xs = floorCost S q cs xs +
      if k ∈ cs ∧ pop (S k) xs % 2 = 1 then δ else 0 := by
  induction cs with
  | nil => simp [floorCost]; grind
  | cons i cs ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    rw [floorCost,floorCost,ih nd]
    by_cases e : i = k
    · subst i
      rcases (show pop (S k) xs % 2 = 0 ∨ pop (S k) xs % 2 = 1 by omega) with m|m <;>
        simp [notin,m,bump,copies] <;> grind
    simp only [bump,List.mem_cons,e,↓reduceIte]
    grind

theorem partialMark (p : Prices P) (δ : P) (nd : cs.Nodup) (sub : w.keys ⊆ cs)
    (f : Footprint w J v xs) (pend : Pending w H J) (hk : k ∈ w.keys)
    (low : Below w.S k H) (axis : slot w k i) (inside : w.S H i = true) :
    cost w cs xs (mark p k i δ) = cost w cs xs p + if w.S k v then δ else 0 := by
  unfold cost gap
  have sz := (List.nodup_cons.mp f.nd).2
  change price (bump p.a i δ) xs - floorCost w.S (bump p.q k δ) cs xs = _
  rw [bumpPrice _ _ _ sz,bumpFloor _ _ _ _ _ nd]
  have e := f.stored _ hk _ axis
  rcases pend with up|aside
  · have mem := e.mpr (up _ inside)
    have odd := parity f hk (fun x h => up _ (low _ h))
    cases h : w.S k v <;> simp [mem,sub hk,odd,h] <;> grind
  · have outside (x) (hx : x ∈ v::xs) : w.S k x ≠ true := by
      intro h
      exact Bool.false_ne_true ((aside _ (low _ h)).symm.trans (f.inside x hx))
    have zero := (ParityTight.zero (xs:=xs) (w.S k)).mpr
      (fun x hx => outside x (List.mem_cons_of_mem _ hx))
    have no : i ∉ xs := fun hi => Bool.false_ne_true ((aside i inside).symm.trans (e.mp hi))
    have noV := outside v List.mem_cons_self
    simp [zero,no,noV]; grind

theorem raiseCost (p : Prices P) (δ : P) (nd : cs.Nodup) (sub : w.keys ⊆ cs)
    (f : Footprint w J v xs) (pend : Pending w H J) (hm : H ∈ w.keys)
    (m : ks ⊆ w.keys) (pr : ∀ k ∈ ks, k ≠ H ∧ Below w.S k H) :
    cost w cs xs (raise w δ ks p) =
      cost w cs xs p + copies δ (pop (belongs w v) ks) := by
  induction ks generalizing p with
  | nil => rw [raise,pop,copies]; grind
  | cons k ks ih =>
    obtain ⟨ne,low⟩ := pr _ List.mem_cons_self
    have hk := m (List.mem_cons_self (a:=k))
    have h := slotInside hk hm ne low (budSlot _ _)
    rw [raise,ih _ (fun _ e => m (List.mem_cons_of_mem _ e))
      (fun _ e => pr _ (List.mem_cons_of_mem _ e)),
      partialMark _ _ nd sub f pend hk low (budSlot _ _) h,pop]
    cases r : w.S k v <;> simp [belongs,r,Nat.add_comm 1,copies] <;> grind

/-- Exact equality, not just a one-step inequality; no one-round assumption. -/
theorem preserve (p : Prices P) (δ : P) (nd : cs.Nodup) (sub : w.keys ⊆ cs)
    (f : Footprint w J v xs) (pend : Pending w H J) (l : Layer w H ks) :
    cost w cs xs (move w H ks δ p) = cost w cs xs p := by
  rw [move,raiseCost _ _ nd sub f pend l.root l.known l.proper,
    partialMark _ _ nd sub f pend l.root (fun _ h => h) (tipSlot _ _) (sides l.root).1,
    countReal l f.vertex]
  cases e : w.S H v <;> simp [copies] <;> grind

#print axioms tipSlot
#print axioms budSlot
#print axioms sides
#print axioms slotInside
#print axioms countReal
#print axioms bumpPrice
#print axioms bumpFloor
#print axioms partialMark
#print axioms raiseCost
#print axioms preserve
end RebuildMove
