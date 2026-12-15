import RebuildLimbs

/-! Signed pre-closure labels as an integer tangent vector.
bare is the derivative of the element price on a bare line and
σ k the signed label of a maximal child k. -/
namespace RebuildVirtual
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry RebuildMove RebuildPrices RebuildLive RebuildLimbs

structure Bare (w : World) (ks : List Nat) (a : Nat → Int) : Prop where
  line : ∀ e ∈ w.G, a e.1 + a e.2 = 0
  dummy : ∀ j ∈ w.keys, ∀ i, slot w j i → a i = 0
  child : ∀ k ∈ ks, ∀ i ∈ w.panel, w.S k i = true → a i = 0

def depth (w : World) (σ : Nat → Int) (ks : List Nat) (i : Nat) :=
  price (fun k => if w.S k i then σ k else 0) ks

def kids (w : World) (σ : Nat → Int) : List Nat → Prices Int → Prices Int
  | [], p => p
  | k::ks, p => kids w σ ks (mark p k (bud w k) (σ k))

def trial (w : World) (H : Nat) (ks : List Nat) (a σ : Nat → Int) :=
  kids w σ ks (mark ⟨a, fun _ => 0⟩ H (tip w H) (-1))

def role (w : World) (H : Nat) (ks : List Nat) (a σ : Nat → Int) (i : Nat) :=
  depth w σ ks i - (trial w H ks a σ).a i

variable {w : World} {H i j v k : Nat} {ks cs xs : List Nat} {a σ : Nat → Int}

theorem zeroPrice {V : Type} {f : V → Int} {xs : List V}
    (z : ∀ x ∈ xs, f x = 0) : price f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + price f xs = _
    rw [z _ List.mem_cons_self,ih (fun _ h => z _ (List.mem_cons_of_mem _ h))]
    rfl

theorem addPrice (f : Nat → Int) (xs ys : List Nat) :
    price f (xs++ys) = price f xs + price f ys := by
  induction xs with
  | nil => change price f ys = 0 + price f ys; omega
  | cons x xs ih =>
    change f x + price f (xs++ys) = f x + price f xs + price f ys
    omega

theorem filteredPrice (a : Nat → Int) (f : Nat → Bool) (xs : List Nat) :
    price a (xs.filter f) = price (fun x => if f x then a x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases e : f x <;> simp [e,price] at ih ⊢ <;> omega

theorem realSum (b : Bare w ks a) (f : Footprint w H v xs) : price a xs = -a v := by
  let m := fun i => if decide (i ∈ v::xs) then a i else 0
  have pair : ∀ e ∈ w.G, m e.1 + m e.2 = (0:Int) := by
    intro e he
    by_cases h : e.1 ∈ v::xs
    · simpa only [m,decide_eq_true_eq,ite_eq_left,h,(f.complete _ he).mp h] using b.line _ he
    simp only [m,decide_eq_true_eq,h,show e.2 ∉ v::xs from fun t => h ((f.complete _ he).mpr t)]; rfl
  have d : price m (ends (w.keys.map w.t)) = 0 := by
    apply zeroPrice
    intro i hi
    obtain ⟨t,ht,s⟩ := ParityTight.ends_iff.mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    simp [m,b.dummy j hj i s]
  have real : price m (ends w.G) = 0 := by
    rw [signed_price m (fun _ => 0) w.G pair]
    exact zeroPrice (fun _ _ => rfl)
  have total : price a (v::xs) = 0 := by
    rw [price_perm _ (filterPanel f),filteredPrice,World.panel]
    change price m (ends w.G ++ ends (w.keys.map w.t)) = 0
    rw [addPrice,real,d]; rfl
  change a v + price a xs = 0 at total
  omega

theorem baseCost (b : Bare w ks a) (f : Footprint w H v xs) (cs : List Nat) :
    RebuildMove.cost w cs xs ⟨a,fun _ => 0⟩ = -a v := by
  have z : floorCost w.S (fun _ => (0:Int)) cs xs = 0 := by
    induction cs with
    | nil => rfl
    | cons _ cs ih =>
      rw [floorCost,ParityTight.copies_zero,ih]; rfl
  change price a xs - floorCost w.S (fun _ => (0:Int)) cs xs = _
  rw [realSum b f,z]
  omega

theorem kidsCost (p : Prices Int) (σ : Nat → Int) (nd : cs.Nodup) (sub : w.keys ⊆ cs)
    (f : Footprint w H v xs) (known : ks ⊆ w.keys)
    (pr : ∀ k ∈ ks, k ≠ H ∧ Below w.S k H) :
    RebuildMove.cost w cs xs (kids w σ ks p) =
      RebuildMove.cost w cs xs p + depth w σ ks v := by
  induction ks generalizing p with
  | nil =>
    change RebuildMove.cost w cs xs p = RebuildMove.cost w cs xs p + 0
    omega
  | cons k ks ih =>
    obtain ⟨ne,low⟩ := pr k List.mem_cons_self
    have hk := known (List.mem_cons_self (a:=k))
    have inc := slotInside hk f.parent ne low (budSlot w k)
    have pend : Pending w H H := .inl (fun _ h => h)
    rw [kids,ih _ (fun _ h => known (List.mem_cons_of_mem _ h))
      (fun _ h => pr _ (List.mem_cons_of_mem _ h)),
      partialMark _ _ nd sub f pend hk low (budSlot _ _) inc]
    change _ = RebuildMove.cost w cs xs p + ((if w.S k v then σ k else 0) + depth w σ ks v)
    omega

theorem kidsPrice (p : Prices Int) (σ : Nat → Int) (off : ∀ k ∈ ks, i ≠ bud w k) :
    (kids w σ ks p).a i = p.a i := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [kids,ih _ (fun _ h => off _ (List.mem_cons_of_mem _ h))]
    simp [mark,bump,off _ List.mem_cons_self]

theorem kidsCut (w : World) (p : Prices Int) (σ : Nat → Int) (k : Nat) (nd : ks.Nodup) :
    (kids w σ ks p).q k = p.q k + if k ∈ ks then σ k else 0 := by
  induction ks generalizing p with
  | nil => simp [kids]
  | cons j js ih =>
    obtain ⟨off,n⟩ := List.nodup_cons.mp nd
    rw [kids,ih _ n]
    by_cases e : k = j
    · subst j; simp [mark,bump,off]
    simp [mark,bump,e]

theorem trialCut (l : Limbs w H ks) (a σ : Nat → Int) (k : Nat) :
    (trial w H ks a σ).q k =
      if k = H then -1 else if k ∈ ks then σ k else 0 := by
  rw [trial,kidsCut _ _ _ _ l.nd]
  by_cases e : k = H
  · subst k
    have off : H ∉ ks := fun h => (l.proper _ h).1 rfl
    simp [mark,bump,off]
  simp [mark,bump,e]

theorem trialReal (l : Limbs w H ks) (a σ : Nat → Int) (m : i ∈ ends w.G) :
    (trial w H ks a σ).a i = a i := by
  have no (k) (hk : k ∈ w.keys) (x) (hx : slot w k x) : i ≠ x :=
    (List.nodup_append.mp w.labels).2.2 _ m _ (slotEnd hk hx)
  rw [trial,kidsPrice _ _ (fun _ h => no _ (l.known h) _ (budSlot _ _))]
  simp [mark,bump,no _ l.root _ (tipSlot _ _)]

theorem trialCost (l : Limbs w H ks) (b : Bare w ks a) (σ : Nat → Int)
    (nd : cs.Nodup) (sub : w.keys ⊆ cs) (f : Footprint w H v xs) :
    RebuildMove.cost w cs xs (trial w H ks a σ) = role w H ks a σ v - 1 := by
  have pend : Pending w H H := .inl (fun _ h => h)
  rw [role,trialReal l _ _ f.vertex,trial,kidsCost _ _ nd sub f l.known l.proper,
    partialMark _ _ nd sub f pend l.root (fun _ h => h) (tipSlot w H) (sides l.root).1,
    baseCost b f,ite_eq_left (f.inside _ List.mem_cons_self)]
  omega

#print axioms zeroPrice
#print axioms addPrice
#print axioms filteredPrice
#print axioms realSum
#print axioms baseCost
#print axioms kidsCost
#print axioms kidsPrice
#print axioms kidsCut
#print axioms trialCut
#print axioms trialReal
#print axioms trialCost

end RebuildVirtual
