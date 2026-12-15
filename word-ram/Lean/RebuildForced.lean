import RebuildVirtual
/-! Every original point is forced to have positive sign. This is a
consequence of exact saturation and the search closure rule; no price
update or new minor witness is supplied as an assumption. -/
namespace RebuildForced
open Lean.Grind ParityBud ParityOptimal ParityShieldTerm ParityProgressShape
  ParityConnectGate RebuildGeometry RebuildMove RebuildPrices RebuildLive RebuildLimbs
  RebuildVirtual RebuildSlack RebuildTangent

variable {w : World} {H i j v k : Nat} {ks cs xs : List Nat} {a σ : Nat → Int}

theorem trialChild (l : Limbs w H ks) (b : Bare w ks a) (σ : Nat → Int)
    (hk : k ∈ ks) (hi : i ∈ w.panel) (inside : w.S k i = true) :
    (trial w H ks a σ).a i = 0 := by
  obtain ⟨nt,nb⟩ := noSlots l hk inside
  rw [trial,kidsPrice _ _ nb]
  simp [mark,bump,nt,b.child _ hk _ hi inside]

theorem noOverlapSep (p : Prices Int) (σ : Nat → Int) (nd : cs.Nodup)
    (sub : ks ⊆ cs) (diff : ¬ sameChild w ks i j) :
    sep w.S (kids w σ ks p).q cs i j =
      sep w.S p.q cs i j + depth w σ ks i + depth w σ ks j := by
  induction ks generalizing p with
  | nil =>
    change sep w.S p.q cs i j = sep w.S p.q cs i j + 0 + 0
    omega
  | cons k ks ih =>
    have hk := sub (List.mem_cons_self (a:=k))
    have tail : ¬ sameChild w ks i j := by
      rintro ⟨k,h,m,n⟩
      exact diff ⟨k,List.mem_cons_of_mem _ h,m,n⟩
    rw [kids,ih _ (fun _ h => sub (List.mem_cons_of_mem _ h)) tail]
    change sep w.S (bump p.q k (σ k)) cs i j + depth w σ ks i + depth w σ ks j =
      sep w.S p.q cs i j + ((if w.S k i then σ k else 0) + depth w σ ks i) +
        ((if w.S k j then σ k else 0) + depth w σ ks j)
    rw [bumpSep _ _ _ _ _ _ nd]
    have off : w.S k i = true → w.S k j = true → False :=
      fun m n => diff ⟨k,List.mem_cons_self,m,n⟩
    cases x : w.S k i <;> cases y : w.S k j <;>
      simp [hk,x,y] at off ⊢ <;> omega

theorem sameSep (p : Prices Int) (σ : Nat → Int) (nd : cs.Nodup)
    (agree : ∀ k ∈ ks, w.S k i = w.S k j) :
    sep w.S (kids w σ ks p).q cs i j = sep w.S p.q cs i j := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih =>
    rw [kids,ih _ (fun _ h => agree _ (List.mem_cons_of_mem _ h))]
    change sep w.S (bump p.q k (σ k)) cs i j = _
    rw [bumpSep _ _ _ _ _ _ nd]
    simp [agree _ List.mem_cons_self]

theorem rootSep (a : Nat → Int) (nd : cs.Nodup)
    (x : w.S H i = true) (y : w.S H j = true) :
    sep w.S (mark (P:=Int) ⟨a,fun _ => 0⟩ H (tip w H) (-1)).q cs i j = 0 := by
  change sep w.S (bump (fun _ => (0:Int)) H (-1)) cs i j = 0
  rw [bumpSep _ _ _ _ _ _ nd]
  have z : sep w.S (fun _ => (0:Int)) cs i j = 0 := by
    clear nd
    induction cs with
    | nil => rfl
    | cons k cs ih => simp [sep,ih]
  simp [z,x,y]

theorem virtualDual (l : Limbs w H ks) (b : Bare w ks a) (nd : cs.Nodup)
    (sub : w.keys ⊆ cs) (hi : i ∈ w.panel) (hj : j ∈ w.panel)
    (x : w.S H i = true) (y : w.S H j = true)
    (closed : ¬ sameChild w ks i j → role w H ks a σ i + role w H ks a σ j ≤ 0) :
    sep w.S (trial w H ks a σ).q cs i j ≤
      (trial w H ks a σ).a i + (trial w H ks a σ).a j := by
  by_cases same : sameChild w ks i j
  · obtain ⟨k,hk,m,n⟩ := same
    have agree : ∀ l' ∈ ks, w.S l' i = w.S l' j := by
      intro t ht
      by_cases e : t = k
      · subst t; exact m.trans n.symm
      have u : w.S t i ≠ true := fun r => e (l.disjoint _ ht _ hk _ r m)
      have v : w.S t j ≠ true := fun r => e (l.disjoint _ ht _ hk _ r n)
      grind
    rw [trialChild l b _ hk hi m,trialChild l b _ hk hj n,trial,
      sameSep _ _ nd agree,rootSep _ nd x y]
    omega
  have le := closed same
  unfold role trial at le
  unfold trial
  rw [noOverlapSep _ _ nd (fun _ h => sub (l.known h)) same,rootSep _ nd x y]
  omega

variable {P F : Type} [IntModule P] [LE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [Field F]
variable {s : State F P}

structure Closed (s : State F P) (H : Nat) (ks : List Nat) (a σ : Nat → Int) : Prop where
  limbs : Limbs s.w H ks
  bare : Bare s.w ks a
  unpaid : ∀ k ∈ ks, s.p.q k = 0 → 0 ≤ σ k
  noEdge : ∀ i j, s.M i j ≠ 0 → s.w.S H i = true → s.w.S H j = true →
    sep s.w.S s.p.q s.cs i j = s.p.a i + s.p.a j → ¬sameChild s.w ks i j →
    role s.w H ks a σ i + role s.w H ks a σ j ≤ 0

theorem force (valid : Feasible s.w s.cs s.M s.p) (pos : 0 < s.p.q H)
    (c : Closed s H ks a σ) (f : Waiting s H v) : 1 ≤ role s.w H ks a σ v := by
  obtain ⟨X,Y,m⟩ := f
  let d := trial s.w H ks a σ
  have edge : ∀ k ∈ s.cs, s.p.q k = 0 → 0 ≤ d.q k := by
    intro k _ z
    have ne : k ≠ H := by rintro rfl; grind
    rw [show d = _ from rfl,trialCut c.limbs,ite_eq_right ne]
    split
    · exact c.unpaid _ (by assumption) z
    omega
  have lower : 0 ≤ RebuildMove.cost s.w s.cs (X++Y) d := by
    apply tangent valid m d edge
    intro i j nz x y tight
    obtain ⟨hi,hj⟩ := valid.support _ _ nz
    exact virtualDual c.limbs c.bare s.nd s.keys hi hj x y (c.noEdge _ _ nz x y tight)
  unfold d at lower
  rw [trialCost c.limbs c.bare _ s.nd s.keys m.1.foot] at lower
  omega

#print axioms trialChild
#print axioms noOverlapSep
#print axioms sameSep
#print axioms rootSep
#print axioms virtualDual
#print axioms force

end RebuildForced
