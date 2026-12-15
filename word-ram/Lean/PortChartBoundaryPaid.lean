import PortChartBoundaryEquation
/-! On the full installed minor there is no charged crossing,
not even one: total price is zero and all charges positive. -/
namespace PortChart.Boundary
open Lean.Grind ParityRank ParityBridge ParityInsertAug ParityNonzero
set_option maxHeartbeats 3800000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {M N : Nat→Nat→F} {X Y R C Z : List Nat}
  {x y i j r t : Nat}

open ParityBud ForestLine.CutShear
open ParityPivotDual (col diagonal)
open ParityTight (sep_symm)
variable {P : Type} [IntModule P] [LE P] [LT P]
  [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {S : Nat→Nat→Bool} {q p u : Nat→P} {cs U V : List Nat}
  {a b k : Nat}

variable {W : List Nat} {m : Nat→Nat} {A B : Nat→Nat→F} {s : Nat→P}
  {d e z : Nat}


open ParityOptimal (price_append)

theorem nonnegative (positive : ∀k∈cs,0<q k) :
    0≤sep S q cs x y ∧ (sep S q cs x y=0 → ∀k∈cs,S k x=S k y) := by
  induction cs with
  | nil => simp [sep]
  | cons k cs ih =>
    obtain ⟨a,b⟩:=ih (fun i m=>positive i (List.mem_cons_of_mem _ m))
    have e:=positive k List.mem_cons_self
    rw [sep]
    split
    · next eq =>
      refine ⟨by grind only,?_⟩
      intro h i mi
      rcases List.mem_cons.mp mi with rfl|mi
      · exact eq
      exact b (by grind only) i mi
    · grind only

theorem subtotal (e : ∀x∈R,0≤p x+p (m x)) :
    0≤price p R+price p (R.map m) ∧
      (price p R+price p (R.map m)=0 → ∀x∈R,p x+p (m x)=0) := by
  induction R with
  | nil =>
    change 0≤(0:P)+0 ∧ _
    constructor
    · grind only
    · simp
  | cons x R ih =>
    obtain ⟨a,b⟩:=ih (fun i mi=>e i (List.mem_cons_of_mem _ mi))
    have t:=e x List.mem_cons_self
    change 0≤(p x+price p R)+(p (m x)+price p (R.map m)) ∧
      ((p x+price p R)+(p (m x)+price p (R.map m))=0 → _)
    refine ⟨by grind only,?_⟩
    intro z i mi
    rcases List.mem_cons.mp mi with rfl|mi
    · grind only
    exact b (by grind only) _ mi

theorem flat (positive : ∀k∈cs,0<q k)
    (fe : ParityCopyDual.Good A R U (sep S q cs) p)
    (ac : C⊆U) (nd : (R++C).Nodup) (one : Only A R C m)
    (zero : price p (R++C)=0) (mx : x∈R) :
    p x+p (m x)=0 ∧ ∀k∈cs,S k x=S k (m x) := by
  have eq := PortChart.Copies.paired nd one.1
  rw [price_append,price_perm p eq] at zero
  have good (a) (ma:a∈R) : sep S q cs a (m a)≤p a+p (m a) :=
    fe _ ma _ (ac (one.1.row _ ma).1) (one.1.row _ ma).2.2
  have nn : ∀a∈R,0≤p a+p (m a) := by
    intro a ma
    have := (nonnegative (S:=S) (x:=a) (y:=m a) positive).1
    have := good a ma
    grind only
  have z:=(subtotal nn).2 zero _ mx
  have ⟨pos,f⟩:=nonnegative (S:=S) (x:=x) (y:=m x) positive
  have := good x mx
  exact ⟨z,f (by grind only)⟩

#print axioms nonnegative
#print axioms subtotal
#print axioms flat
end PortChart.Boundary
