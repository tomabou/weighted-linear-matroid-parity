import PortChartRack

namespace PortChart.Exit
open Lean.Grind ParityBR ParityRank ParityBridge ParityBud ForestLine.Executable ForestSquare
  ParityPeelMixed ParityNonzero ParityInstall ParityConnectSlots ParityPeelPass ParityInsertAug ParityProjection ParityConnectGate
variable {F Q : Type} [Field F] [DecidableEq F] [IntModule Q] [LE Q] [LT Q]
  {b : Proposal F Q} {G : Graph Nat} {m : Nat→Nat} {r i j k : Nat}
  {A I K : Nat→Nat→F} {rs : List Nat}

open ParityCode ParityPrice ParityLayout

omit [IntModule Q] [LE Q] [LT Q] in
theorem maskAxis (b : Proposal F Q) (k : Nat) {i : Nat} (m : i∈(rack b).axes) :
    mask b k i=b.zones k i := ite_eq_left m

omit [IntModule Q] [LE Q] [LT Q] in
theorem maskLive (b : Proposal F Q) (m : mask b k i=true) :
    i∈(rack b).axes ∧ b.zones k i=true := by
  unfold mask at m
  split at m
  · exact ⟨by assumption,m⟩
  contradiction

variable (h : Annotated b G)
include h

theorem Annotated.own (mi : i∈roster b) (mj : j∈roster b) :
    mask b i (twin b j).1 ≠ mask b i (twin b j).2 ↔ i=j := by
  have x := h.rosterOrder.subset mi
  have y := h.rosterOrder.subset mj
  obtain ⟨l,r⟩ := h.twinIn y
  rw [maskAxis b i l,maskAxis b i r]
  exact splitKey (h.indexed y).2 x

omit [IntModule Q] [LE Q] [LT Q] h in
theorem maskChild (sub : Below b.zones i j) : Below (mask b) i j := by
  intro x hx
  have ⟨m,v⟩ := maskLive b hx
  rw [maskAxis b j m];exact sub _ v

theorem Annotated.laminar : Laminar (mask b) (roster b) := by
  intro i mi j mj
  rcases h.scan.lam _ (h.rosterOrder.subset mi) _ (h.rosterOrder.subset mj) with p|p|p
  · exact .inl (maskChild p)
  · exact .inr (.inl (maskChild p))
  right;right
  intro x hx
  have ⟨m,v⟩ := maskLive b hx
  rw [maskAxis b j m];exact p _ v

theorem Annotated.below (mi : i∈roster b) (mj : j∈roster b) (sub : Below (mask b) i j) :
    Below b.zones i j := by
  rcases h.scan.lam _ (h.rosterOrder.subset mi) _ (h.rosterOrder.subset mj) with p|p|p
  · exact p
  · by_cases e : j=i
    · subst j; exact fun _ m=>m
    have ne := (h.own mi mi).mpr rfl
    have eq : mask b j (twin b i).1=mask b j (twin b i).2 :=
      Classical.byContradiction (fun nz=>e ((h.own mj mi).mp nz))
    have q := maskChild p
    have each (x : Nat) : mask b i x=mask b j x := Bool.eq_iff_iff.mpr ⟨sub x,q x⟩
    exact False.elim (ne ((each _).trans (eq.trans (each _).symm)))
  have ne := (h.own mi mi).mpr rfl
  have no (x : Nat) : mask b i x=false := by
    cases e : mask b i x
    · rfl
    have on := (maskLive b e).2
    have also := (maskLive b (sub x e)).2
    exact False.elim (Bool.false_ne_true ((p _ on).symm.trans also))
  exact False.elim (ne ((no _).trans (no _).symm))

theorem Annotated.nesting :
    (roster b).reverse.Pairwise (fun i j=>¬Below (mask b) j i) := by
  have q := ParityConnectSlots.order h.scan
  have r : (roster b).reverse.Pairwise (fun i j=>¬Below b.zones j i) := by
    rw [roster,List.reverse_reverse];exact q
  exact r.imp_of_mem (fun m n p s => p (h.below (List.mem_reverse.mp n) (List.mem_reverse.mp m) s))

theorem Annotated.separation (mi : i∈(rack b).axes) (mj : j∈(rack b).axes) :
    sep (mask b) b.p (roster b) i j = b.amount i j := by
  rw [ParityInvariantCuts.permutation h.rosterOrder,Proposal.amount]
  induction b.cs with
  | nil => rfl
  | cons k cs ih => rw [sep,sep,maskAxis b _ mi,maskAxis b _ mj,ih]

omit h
variable {P : Type} [IntModule P] [LE P]

def reserve (b : Proposal F (Lex P)) : Books P := ⟨roster b,twin b,mask b,b.p,b.signed⟩

#print axioms maskAxis
#print axioms maskLive
#print axioms Annotated.own
#print axioms maskChild
#print axioms Annotated.laminar
#print axioms Annotated.below
#print axioms Annotated.nesting
#print axioms Annotated.separation
end PortChart.Exit
