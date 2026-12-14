import PortPriceBankPaint
import PortPivotRestart

/-! Prove that the two physical publish branches match the signed
restart heights of the actual post-pivot basis. -/
namespace PortChart.PriceBank
open Lean.Grind PortChart PortPivot PortController PortEvent SinglePortStart ParityCode
open ParityPrice (Lex)
open ParityPriceDigits (count)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] (D : Job F P)

def eventTime := clock D.sc D.u D.x D.d

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem kind_live (j : Nat) :
    0 < D.kind j ↔ Live D.u j (gate D.u j) := by
  unfold Job.kind
  split <;> next h => first | split <;> simp_all | simp_all

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem oriented (j : Nat) :
    2≤D.kind j → lead D.u j=2*j+1 ∧ trail D.u j=2*j := by
  unfold Job.kind
  split
  next h =>
    split
    next q => simp [PortPivot.lead,PortPivot.trail,q]
    next q => omega
  next h => omega

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem oriented_else (j : Nat) (h : ¬2≤D.kind j) :
    (lead D.u j=2*j ∧ trail D.u j=2*j+1) ∨ ¬Live D.u j (gate D.u j) := by
  by_cases e : Live D.u j (gate D.u j)
  · left
    unfold Job.kind at h
    rw [ite_eq_left e] at h
    have q : X D.u j (gate D.u j)≠0 := by intro z; rw [ite_eq_left z] at h;omega
    simp [PortPivot.lead,PortPivot.trail,q]
  · exact .inr e

def ordinaryPair (j : Nat) : Lex P × Lex P :=
  let q := pairPrice D.x j
  let v := shift D.u D.x (eventTime D) j
  let neg := decide (j=D.d.line)
  if 2≤D.kind j then (signed (q-v) neg,signed (q+v) neg)
  else (signed (q+v) neg,signed (q-v) neg)

def launchPair (i : Nat) : Lex P × Lex P :=
  let q := pairPrice D.x (count D.u+i)
  let v := eventTime D
  let neg := decide (i≠D.d.top ∧ i≠D.d.mate)
  (signed (q+v) neg,q-v)

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem ordinary_ok {j : Nat} (h : j<count D.u) :
    (ordinaryPair D j).1=resumeH D.u D.sc D.x D.d (2*j) ∧
    (ordinaryPair D j).2=resumeH D.u D.sc D.x D.d (2*j+1) := by
  have e := ordinary_member D.even D.offer h
  simp only [ordinaryPair,resumeH,signed,decide_eq_true_eq,e.1,e.2]
  change _ ∧ _
  by_cases f : 2≤D.kind j
  · rw [ite_eq_left f]
    obtain ⟨l,r⟩ := oriented D j f
    have lem₁ := atTrail (u:=D.u) h D.x (eventTime D)
    have lem₂ := atLead (u:=D.u) h D.x (eventTime D)
    rw [r] at lem₁
    rw [l] at lem₂
    simp only [eventTime] at lem₁ lem₂ ⊢
    rw [lem₁,lem₂]
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_right f]
    rcases oriented_else D j f with ⟨l,r⟩|dark
    · have lem₁ := atLead (u:=D.u) h D.x (eventTime D)
      have lem₂ := atTrail (u:=D.u) h D.x (eventTime D)
      rw [l] at lem₁
      rw [r] at lem₂
      simp only [eventTime] at lem₁ lem₂ ⊢
      rw [lem₁,lem₂]
      exact ⟨rfl,rfl⟩
    · have no : ¬started D.u D.x (eventTime D) j := fun s => dark s.1
      have idle := idle (u:=D.u) (x:=D.x) (t:=eventTime D) (j:=j) no
      have sh : shift D.u D.x (eventTime D) j=0 := by rw [shift,ite_eq_right no]
      have same (i : Nat) (n : i/2=j) :
          atPrice D.u D.x (eventTime D) i=pairPrice D.x j := by
        unfold atPrice; rw [n,ite_eq_left h]
        split <;> first | exact idle.1 | exact idle.2
      simp only [eventTime] at same sh ⊢
      rw [same _ (by omega),same _ (by omega),sh]
      simp [AddCommMonoid.add_zero,AddCommGroup.sub_eq_add_neg,AddCommGroup.neg_zero]

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem launch_ok {i : Nat} (h : i<D.u.m) :
    (launchPair D i).1=resumeH D.u D.sc D.x D.d (root D.u i) ∧
    (launchPair D i).2=resumeH D.u D.sc D.x D.d (root D.u i+1) := by
  have eq (r : Nat) : root D.u i ≠ root D.u r ↔ i≠r := by unfold root;omega
  have e := launch_member D.even D.offer h
  simp only [launchPair,resumeH,signed,decide_eq_true_eq,ite_eq_right e.2,e.1,eq,atRoot D.even]
  simp only [and_comm (a:=i≠D.d.mate),rootCost]
  have op : atPrice D.u D.x (eventTime D) (root D.u i+1) =
      pairPrice D.x (count D.u+i)-eventTime D := by
    unfold atPrice
    rw [launchIndex D.u D.even]
    have a : (2*(count D.u+i)+1)/2=count D.u+i := by omega
    have b : ¬ count D.u+i<count D.u := by omega
    have c : ¬ (2*(count D.u+i)+1)%2=0 := by omega
    rw [a,ite_eq_right b,ite_eq_right c]
  simp only [eventTime] at op ⊢
  rw [op]
  constructor <;> first | rfl | trivial

#print axioms ordinary_ok
#print axioms launch_ok
end PortChart.PriceBank
