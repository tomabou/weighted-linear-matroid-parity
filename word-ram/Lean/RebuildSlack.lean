import RebuildMove
/-!
# Global dual feasibility of the *computed* local move
Only edges joining positive vertices in different units require a cap.
No cap is demanded on edges crossing the boundary to an ancestor, or on
zero entries of the fundamental panel.
-/
namespace RebuildSlack
open Lean.Grind ParityBud ParityOptimal ParityConnectGate RebuildGeometry RebuildMove
variable {w : World} {H i j k : Nat} {ks cs : List Nat}

def splitAt (w : World) (i j k : Nat) := (w.S k i ^^ w.S k j)
def positive (w : World) (H : Nat) (ks : List Nat) (i : Nat) :=
  0 < pop (belongs w i) ks + (isTip w H i).toNat
def sameChild (w : World) (ks : List Nat) (i j : Nat) :=
  ∃ k ∈ ks, w.S k i = true ∧ w.S k j = true

def critical (w : World) (H : Nat) (ks : List Nat) (i j : Nat) :=
  positive w H ks i ∧ positive w H ks j ∧ ¬sameChild w ks i j

def gain (w : World) (H : Nat) (ks : List Nat) (i j : Nat) :=
  pop (isBud w i) ks + pop (isBud w j) ks + (splitAt w i j H).toNat
def loss (w : World) (H : Nat) (ks : List Nat) (i j : Nat) :=
  (isTip w H i).toNat + (isTip w H j).toNat + pop (splitAt w i j) ks

theorem splitCount (w : World) (ks : List Nat) (i j : Nat) :
    pop (splitAt w i j) ks ≤ pop (belongs w i) ks + pop (belongs w j) ks := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [pop,pop,pop]
    cases x : w.S k i <;> cases y : w.S k j <;>
      simp only [splitAt,belongs,x,y] at * <;> simp at * <;> omega

theorem common (s : sameChild w ks i j) :
    pop (splitAt w i j) ks + 2 ≤ pop (belongs w i) ks + pop (belongs w j) ks := by
  obtain ⟨k,hk,x,y⟩ := s
  have p := List.perm_cons_erase hk
  rw [pop_perm _ p,pop_perm (belongs w i) p,pop_perm (belongs w j) p,pop,pop,pop]
  have low := splitCount w (ks.erase k) i j
  simp [splitAt,belongs,x,y] at low ⊢
  omega

theorem units (l : Layer w H ks) (ix : i ∈ w.panel) (jy : j ∈ w.panel) :
    loss w H ks i j ≤ gain w H ks i j + 2 ∧
      (¬critical w H ks i j → loss w H ks i j ≤ gain w H ks i j) := by
  have x := l.partition i ix
  have y := l.partition j jy
  have b := splitCount w ks i j
  have c := @common w i j ks
  unfold gain loss critical positive
  have h : (splitAt w i j H).toNat + (w.S H i).toNat + (w.S H j).toNat =
      if w.S H i || w.S H j then 2 else 0 := by
    unfold splitAt
    cases w.S H i <;> cases w.S H j <;> rfl
  by_cases shared : sameChild w ks i j
  · have strong := c shared
    cases a : w.S H i <;> cases d : w.S H j <;> simp only [a,d,Bool.toNat_false,Bool.toNat_true,Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte] at x y h <;> omega
  cases a : w.S H i <;> cases d : w.S H j <;> simp only [a,d,Bool.toNat_false,Bool.toNat_true,Bool.false_or,Bool.true_or,Bool.false_eq_true,↓reduceIte] at x y h <;>
    simp only [shared,not_false_eq_true,and_true] <;> omega

variable {P : Type} [IntModule P]

theorem copiesAdd (δ : P) (n m : Nat) :
    copies δ (n+m) = copies δ n + copies δ m := by
  induction n with
  | zero => rw [Nat.zero_add,copies]; grind
  | succ n ih => rw [Nat.succ_add,copies,copies,ih]; grind

theorem bumpSep (w : World) (q : Nat → P) (δ : P) (k i j : Nat)
    (nd : cs.Nodup) :
    sep w.S (bump q k δ) cs i j = sep w.S q cs i j +
      if k ∈ cs ∧ w.S k i ≠ w.S k j then δ else 0 := by
  induction cs with
  | nil => simp [sep]; grind
  | cons x cs ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    rw [sep,sep,ih nd]
    by_cases e : x = k
    · subst x
      by_cases eq : w.S k i = w.S k j <;> simp [eq,bump,off] <;> grind
    simp only [bump,List.mem_cons,e,↓reduceIte]
    grind

theorem raisedPrice (w : World) (p : Prices P) (δ : P) (ks : List Nat) (i : Nat) :
    (raise w δ ks p).a i = p.a i + copies δ (pop (isBud w i) ks) := by
  induction ks generalizing p with
  | nil => rw [raise,pop,copies]; grind
  | cons k ks ih =>
    rw [raise,ih,pop]
    by_cases e : i = bud w k
    · simp only [mark,bump,isBud,e,↓reduceIte,decide_true,Bool.toNat_true,Nat.one_add,copies]
      grind
    simp only [mark,bump,isBud,e,↓reduceIte,decide_false,Bool.toNat_false,Nat.zero_add]

theorem raisedSep (w : World) (p : Prices P) (δ : P) (i j : Nat)
    (nd : cs.Nodup) (sub : ks ⊆ cs) :
    sep w.S (raise w δ ks p).q cs i j =
      sep w.S p.q cs i j + copies δ (pop (splitAt w i j) ks) := by
  induction ks generalizing p with
  | nil => rw [raise,pop,copies]; grind
  | cons k ks ih =>
    have hk := sub (List.mem_cons_self (a:=k))
    rw [raise,ih _ (fun _ h => sub (List.mem_cons_of_mem _ h)),pop]
    change sep w.S (bump p.q k δ) cs i j + _ = _
    rw [bumpSep _ _ _ _ _ _ nd]
    cases x : w.S k i <;> cases y : w.S k j <;> simp [splitAt,hk,x,y,Nat.one_add,copies] <;> grind

theorem newPrice (w : World) (p : Prices P) (δ : P) (H : Nat) (ks : List Nat) (i : Nat) :
    (move w H ks δ p).a i + copies δ (isTip w H i).toNat =
      p.a i + copies δ (pop (isBud w i) ks) := by
  rw [move,raisedPrice]
  by_cases e : i = tip w H <;> simp [mark,bump,isTip,e,copies] <;> grind

theorem newSep (p : Prices P) (δ : P) (i j : Nat)
    (l : Layer w H ks) (nd : cs.Nodup) (sub : w.keys ⊆ cs) :
    sep w.S (move w H ks δ p).q cs i j + copies δ (splitAt w i j H).toNat =
      sep w.S p.q cs i j + copies δ (pop (splitAt w i j) ks) := by
  rw [move,raisedSep w _ _ _ _ nd (fun _ h => sub (l.known h))]
  change sep w.S (bump p.q H (-δ)) cs i j + _ + _ = _
  rw [bumpSep _ _ _ _ _ _ nd]
  cases x : w.S H i <;> cases y : w.S H j <;>
    simp [splitAt,sub l.root,x,y,copies] <;> grind

def slack (w : World) (cs : List Nat) (p : Prices P) (i j : Nat) :=
  p.a i + p.a j - sep w.S p.q cs i j

theorem change (p : Prices P) (δ : P) (i j : Nat)
    (l : Layer w H ks) (nd : cs.Nodup) (sub : w.keys ⊆ cs) :
    slack w cs (move w H ks δ p) i j + copies δ (loss w H ks i j) =
      slack w cs p i j + copies δ (gain w H ks i j) := by
  have a := newPrice w p δ H ks i
  have b := newPrice w p δ H ks j
  have e := newSep p δ i j l nd sub
  simp only [slack,loss,gain,copiesAdd]
  grind

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem copiesLe {δ : P} (step : 0 ≤ δ) {n m : Nat} (h : n ≤ m) :
    copies δ n ≤ copies δ m := by
  rw [← Nat.add_sub_of_le h,copiesAdd]
  have a := copies_nonneg step (m-n)
  grind

/-- No support-graph assumption on edges with endpoints outside the layer.
Only the two positive endpoints in different children can incur loss. -/
theorem feasible (p : Prices P) {δ : P} (step : 0 ≤ δ)
    (l : Layer w H ks) (nd : cs.Nodup) (sub : w.keys ⊆ cs)
    (ix : i ∈ w.panel) (jy : j ∈ w.panel)
    (was : sep w.S p.q cs i j ≤ p.a i + p.a j)
    (cap : critical w H ks i j → δ + δ ≤ slack w cs p i j) :
    sep w.S (move w H ks δ p).q cs i j ≤
      (move w H ks δ p).a i + (move w H ks δ p).a j := by
  have c := change p δ i j l nd sub
  obtain ⟨two,out⟩ := units l ix jy
  by_cases hit : critical w H ks i j
  · have e := cap hit
    have b := copiesLe step two
    rw [copiesAdd,show copies δ 2 = δ + δ by rw [copies,copies,copies]; grind] at b
    unfold slack at c e
    grind
  have b := copiesLe step (out hit)
  unfold slack at c
  grind

#print axioms splitCount
#print axioms common
#print axioms units
#print axioms copiesAdd
#print axioms bumpSep
#print axioms raisedPrice
#print axioms raisedSep
#print axioms newPrice
#print axioms newSep
#print axioms change
#print axioms copiesLe
#print axioms feasible
end RebuildSlack
