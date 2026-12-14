import PortChartMotion

/-! A single-change identity for the depth and separation sums. No laminarity assumption and no movement on hidden interior owners are used. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

namespace Pulse
omit [LE P] [DecidableLE P]
section
variable {cs : List Nat} {q q' : Nat → Lex P} {χ : Nat → Bool}
def amount (χ : Nat → Bool) (q : Nat → Lex P) : List Nat → Lex P
  | [] => 0
  | k::ks => (if χ k then q k else 0)+amount χ q ks

theorem amount_eq (eq : ∀ r∈cs, χ r=true → q' r=q r) :
    amount χ q' cs=amount χ q cs := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    rw [amount,amount,ih (fun l m=>eq l (List.mem_cons_of_mem _ m))]
    cases v : χ r with
    | false => simp only [Bool.false_eq_true,ite_false]
    | true => rw [eq r List.mem_cons_self v]

theorem amount_one (nd : cs.Nodup) (m : l∈cs)
    (eq : ∀ r∈cs,r≠l→χ r=true → q' r=q r) (d : q' l=q l+δ) :
    amount χ q' cs=amount χ q cs+(if χ l then δ else 0) := by
  induction cs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    rw [amount,amount]
    have rest : ∀ k∈rs,k≠l→χ k=true→q' k=q k := fun k v=>eq k (List.mem_cons_of_mem _ v)
    rcases List.mem_cons.mp m with e|v
    · subst r
      rw [amount_eq (fun k mk=>rest k mk (fun h=>ne (h ▸ mk))),d]
      split <;> grind
    have h : r≠l := fun e=>ne (e.symm ▸ v)
    rw [ih nd' v rest]
    have h' := eq r List.mem_cons_self h
    split <;> grind

theorem amount_depth (S : Nat → Nat → Bool) (q : Nat → Lex P) (cs : List Nat) (i : Nat) :
    depth S q cs i=amount (fun k=>S k i) q cs := by
  induction cs with
  | nil => rfl
  | cons r rs ih => rw [depth,amount,ih]

theorem amount_sep (S : Nat → Nat → Bool) (q : Nat → Lex P) (cs : List Nat) (i j : Nat) :
    sep S q cs i j=amount (fun k=>S k i != S k j) q cs := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    rw [sep,amount,ih]
    cases S r i <;> cases S r j <;> rfl
end

theorem shift0 (r : Role) (p δ : Lex P) : move r p δ=p+move r 0 δ := by
  cases r <;> simp only [move] <;> grind

theorem reverse0 (r : Role) (p δ : Lex P) :
    move (reverseRole r) p δ=p-move r 0 δ := by
  cases r <;> simp only [reverseRole,move] <;> grind

end Pulse
open Pulse
namespace Ports
variable (z : Ports a mark w) (h : Network u a mark w)
include z h
omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem movedHeight (live : i∈a.shelf.axes) (op : a.s.candidate i=true ∨ a.s.g.role i=.idle)
    (δ : Lex P) :
    let out := w.tick a mark δ
    height out.sets out.cs out.p out.q i =
      move (a.s.g.role i) (height w.sets w.cs w.p w.q i) δ := by
  let out := w.tick a mark δ
  change w.p i + velocity a mark δ i - depth w.sets out.q w.cs i =
    move (a.s.g.role i) (w.p i-depth w.sets w.q w.cs i) δ
  rw [amount_depth,amount_depth]
  cases key : mark (a.s.g.block i) with
  | none =>
    have eq : ∀ r∈w.cs,w.sets r i=true → out.q r=w.q r :=
      fun _ m on=>False.elim (Bool.false_ne_true ((z.unmarked h key m).symm.trans on))
    rw [amount_eq eq,shift0]
    simp only [velocity,key]
    grind
  | some d =>
    obtain ⟨l,m,mask,changeQ,static⟩ := z.owner h key δ
    have eq : ∀ r∈w.cs,r≠l→w.sets r i=true→out.q r=w.q r :=
      fun _ mr ne on=>static _ mr ne (h.atKey mr on)
    rw [amount_one h.unique m eq changeQ]
    have yes := mask i live
    by_cases e : i=d
    · subst d
      have no : w.sets l i=false := Bool.eq_false_iff.mpr (fun on=>((yes.mp on).2 rfl))
      rw [shift0 _ (w.p i - _)]
      simp only [velocity,key,no,Bool.false_eq_true,ite_false]
      grind
    have on := yes.mpr ⟨rfl,e⟩
    rw [z.sweep _ _ key _ live rfl e op,reverse0]
    simp only [velocity,key,ite_eq_right e,on,ite_true]
    grind

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] in
theorem innerCost (mi : i∈a.shelf.axes) (mj : j∈a.shelf.axes)
    (key : mark (a.s.g.block i)=some d) (eq : a.s.g.block i=a.s.g.block j)
    (diff : i≠j) (δ : Lex P) :
    let out := w.tick a mark δ
    sep w.sets out.q w.cs i j =
      sep w.sets w.q w.cs i j + (velocity a mark δ i + velocity a mark δ j) := by
  obtain ⟨l,m,mask,changeQ,static⟩ := z.owner h key δ
  have eq' : ∀ r∈w.cs,r≠l→(w.sets r i != w.sets r j)=true→
      (w.tick a mark δ).q r=w.q r := by
    intro r mr ne on
    apply static _ mr ne
    cases v : w.sets r i with
    | true => exact h.atKey mr v
    | false =>
      have v' : w.sets r j=true := by cases v' : w.sets r j <;> simp [v,v'] at *
      exact (h.atKey mr v').trans eq.symm
  dsimp only
  rw [amount_sep,amount_sep,amount_one h.unique m eq' changeQ]
  have x := mask i mi
  have y := mask j mj
  have jmark := eq ▸ key
  simp only [velocity,key,show mark (a.s.g.block j)=some d from jmark]
  congr 1
  have xxx : w.sets l i=decide (i≠d) := Bool.eq_iff_iff.mpr (by simp only [x,decide_eq_true_eq,true_and])
  have yyy : w.sets l j=decide (j≠d) := Bool.eq_iff_iff.mpr (by simp only [y,eq,decide_eq_true_eq,true_and])
  rw [xxx,yyy]
  by_cases eh : i=d <;> by_cases ej : j=d
  · exact False.elim (diff (eh.trans ej.symm))
  · subst i;simp [ej];grind
  · subst j;simp [eh];grind
  simp [eh,ej];grind

#print axioms movedHeight
#print axioms innerCost
end Ports
end Exit
end PortChart
