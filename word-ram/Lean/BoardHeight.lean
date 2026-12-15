import BoardReset
/-!
Pointwise global-height ledger.  At zero-price extensions and Schur
retirements *every* surviving label preserves a-depth.  A local charge
has one precise exception: a current child bud receives 2δ.  This is
a minus site of the local scan, never a current positive site.
-/
namespace BoardHeight
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove RebuildSlack
  RebuildLive RebuildGraft RebuildBorder RebuildHistory ParityProgressWitness
open ParityShieldPort (depth)
variable {F P : Type} [IntModule P] {w : World} {H k i j : Nat}
  {ks cs : List Nat} {s b : State F P} {δ : P} {op : Op P} {ops : List (Op P)}

abbrev h (s : State F P) := height s.w.S s.cs s.p.a s.p.q

theorem bumpDepth (q : Nat → P) (δ : P) (i k : Nat)
    (nd : cs.Nodup) : depth w.S (bump q k δ) cs i = depth w.S q cs i +
      if k ∈ cs ∧ w.S k i then δ else 0 := by
  induction cs with
  | nil => simp [depth]; grind only
  | cons j js ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    rw [depth,depth,ih tail]
    by_cases a : j = k
    · subst j; simp [bump,off]; grind
    simp only [bump,List.mem_cons,a,↓reduceIte]
    grind

theorem layered (p : Prices P) (δ : P) (i : Nat) (nd : cs.Nodup) (sub : ks ⊆ cs) :
    depth w.S (raise w δ ks p).q cs i =
      depth w.S p.q cs i + copies δ (pop (belongs w i) ks) := by
  induction ks generalizing p with
  | nil => rw [raise,pop,copies]; grind only
  | cons k ks ih =>
    have m : k ∈ cs := sub List.mem_cons_self
    rw [raise,ih _ (fun _ h => sub (List.mem_cons_of_mem _ h)),pop]
    change depth w.S (bump p.q k δ) cs i + _ = _
    rw [bumpDepth _ _ _ _ nd]
    cases e : w.S k i <;> simp [belongs,m,e,Nat.one_add,copies] <;> grind

theorem chargeDepth (l : Layer s.w H ks) (δ : P) (i : Nat) :
    depth s.w.S (paid s H ks δ).p.q s.cs i + copies δ (s.w.S H i).toNat =
      depth s.w.S s.p.q s.cs i + copies δ (pop (belongs s.w i) ks) := by
  rw [paid,RebuildMove.move]
  dsimp only
  rw [layered _ _ _ s.nd (fun _ h => s.keys (l.known h))]
  change depth s.w.S (bump s.p.q H (-δ)) s.cs i + _ + _ = _
  rw [bumpDepth _ _ _ _ s.nd]
  cases m : s.w.S H i <;> simp [s.keys l.root,copies] <;> grind

theorem charge (l : Layer s.w H ks) (δ : P) (m : i ∈ s.w.panel) :
    h (paid s H ks δ) i =
      h s i + (copies δ (pop (isBud s.w i) ks) + copies δ (pop (isBud s.w i) ks)) := by
  have eq := chargeDepth l δ i
  rw [←l.partition i m,copiesAdd,copiesAdd] at eq
  have a := newPrice s.w s.p δ H ks i
  change (paid s H ks δ).p.a i + _ = _ at a
  change (paid s H ks δ).p.a i - depth s.w.S (paid s H ks δ).p.q s.cs i =
    s.p.a i - depth s.w.S s.p.q s.cs i + _
  grind only

theorem current (l : Layer s.w H ks) (δ : P) (m : i ∈ s.w.panel)
    (yes : positive s.w H ks i) : h (paid s H ks δ) i = h s i := by
  have p := l.partition i m
  have z : pop (isBud s.w i) ks = 0 := by
    unfold positive at yes
    cases e : s.w.S H i <;> simp [e] at p <;> omega
  rw [charge l δ m,z,copies]; grind only

theorem realCharge (l : Layer s.w H ks) (δ : P) (m : i ∈ ends s.w.G) :
    h (paid s H ks δ) i = h s i := by
  have p := l.partition i (List.mem_append_left _ m)
  have z : pop (isBud s.w i) ks = 0 := by
    rw [countReal l m] at p
    omega
  rw [charge l δ (List.mem_append_left _ m),z,copies]; grind only

variable [Field F]

theorem extend (e : Border s b k) (m : i ∈ s.w.panel) : h b i = h s i := by
  unfold h height
  rw [e.oldA _ m,BoardReset.depthPerm _ _ e.charged,depth,e.zero,e.cuts]
  have q (ts : List Nat) (sub : ts ⊆ s.cs) :
      depth s.w.S b.p.q ts i = depth s.w.S s.p.q ts i := by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      rw [depth,depth,e.oldQ _ (sub List.mem_cons_self),
        ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
  rw [q _ (List.Subset.refl _)]
  split <;> grind only

theorem realEdit (e : Edit s op b) (m : i ∈ ends s.w.G) : h b i = h s i := by
  cases e with
  | graft => rfl
  | add a => exact extend a (List.mem_append_left _ m)
  | drop a => rw [a.real] at m; exact (extend a (List.mem_append_left _ m)).symm
  | charge l t => exact realCharge l t m

theorem realHistory (run : RebuildHistory.Run s ops b) (m : i ∈ ends s.w.G) : h b i = h s i := by
  induction run with
  | nil => rfl
  | cons e _ ih => exact (ih (by rw [(fixed e).2]; exact m)).trans (realEdit e m)

#print axioms charge
#print axioms current
#print axioms extend
#print axioms realHistory
end BoardHeight
