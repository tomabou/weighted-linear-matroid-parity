import PortChartBoundaryOriginal
/-! An equation of the installed exchange matrix, on either orientation.
All selected rows which could disturb a tight through-cut coefficient
are tested together. This avoids assuming a unique copy of an old
selected pair. -/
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


def Equation (A B : Nat→Nat→F) (R C U V : List Nat) :=
  ∀ x∈R,∀ y∈V,x≠y →
    lin C (fun z=>A x z*B z y)=if y∈U then A x y else 0

structure TightTable (A B : Nat→Nat→F) (R C U V : List Nat)
    (S : Nat→Nat→Bool) (q : Nat→P) (cs : List Nat) (p s : Nat→P) (m : Nat→Nat)
    : Prop where
  distinct : (R++C).Nodup
  chosen : Only A R C m
  paired : ∀ x∈R,p x + p (m x)=0 ∧ ∀ k∈cs,S k x=S k (m x)
  moved : Equation A B R C U V
  old : ParityCopyDual.Good A R U (sep S q cs) p
  next : ∀ i∈C,∀ j∈V,B i j≠0 → sep S q cs i j ≤ -p i + s j
  nonneg : ∀ k∈cs,0≤q k
  cols : C⊆U

def Pertinent (C U : List Nat) (S : Nat→Nat→Bool) (q : Nat→P)
    (cs : List Nat) (p s : Nat→P) (y z : Nat) :=
  z∈U ∧ (z=y ∨ z∈C ∧ sep S q cs z y = -p z + s y)

theorem sameSep (eq : ∀ k∈cs,S k x=S k z) :
    sep S q cs x y=sep S q cs z y := by
  induction cs with
  | nil => rfl
  | cons k cs ih =>
    rw [sep,sep,eq k List.mem_cons_self,ih (fun i m=>eq i (List.mem_cons_of_mem _ m))]

theorem subtract (L : List Nat) (u v : Nat→F) (c : F) :
    lin L (fun z=>u z-c*v z)=lin L u-c*lin L v := by
  induction L with
  | nil => simp [lin]; grind
  | cons x l ih =>
    rw [cons_lin,cons_lin,cons_lin,ih]
    grind only

variable (w : TightTable A B R C U V S q cs p s m)
include w

theorem TightTable.interfere (mx : x∈R) (md : d∈R) (my : y∈V)
    (ny : x≠y) (dy : d≠y)
    (a : Nat) (ma : a∈C) (nz : B a y≠0) (f : F)
    (off : A d a=0) (hit : A x a≠0)
    (norm : ∀ z∈U,z=y → A x z=f*A d z) :
    ∃ z∈C,z≠a ∧ (A x z≠0 ∨ f*A d z≠0) ∧
      A x z≠f*A d z ∧ B z y≠0 := by
  have van : lin C (fun z=>(A x z-f*A d z)*B z y)=0 := by
    rw [show (fun z=>(A x z-f*A d z)*B z y)=
        (fun z=>A x z*B z y-f*(A d z*B z y)) by funext z;grind only,
      subtract C (fun z=>A x z*B z y) (fun z=>A d z*B z y) f,
      w.moved _ mx _ my ny,w.moved _ md _ my dy]
    split
    · next m => rw [norm _ m rfl]; grind only
    grind only
  obtain ⟨z,mz,za,neq,byz⟩:=different (List.nodup_append.mp w.distinct).2.1 van ma
    (by rw [off];grind only) nz
  exact ⟨z,mz,za,by grind only,by grind only,byz⟩

theorem TightTable.visits (mx : x∈R) (my : y∈V)
    (fee : sep S q cs x y=p x+s y)
    (mz : z∈C) (next : B z y≠0) (orig : A x z≠0) :
    sep S q cs x z=p x+p z ∧ sep S q cs z y= -p z+s y := by
  have p₀:=w.old _ mx _ (w.cols mz) orig
  have q₀:=w.next _ mz _ my next
  have r₀:=triangle (S:=S) w.nonneg x z y
  grind only

/-- A through-cut shadow row shares (up to a scalar) all its relevant
external entries with a row which has no internal support. -/
theorem TightTable.silent
    (mk : k∈cs) (my : y∈V) (md : d∈R) (dy : d≠y)
    (zero : ∀ a∈C,S k a≠S k y → A d a=0)
    (span : ∀ x∈R,S k x≠S k y → sep S q cs x y=p x+s y →
      ∃ f:F,∀ z∈U,S k z=S k y → (z=y ∨ z∈C ∧ B z y≠0) → A x z=f*A d z)
    (ma : a∈C) (side : S k a≠S k y)
    (price : sep S q cs a y= -p a+s y) : B a y=0 := by
  classical
  let test := fun x=>S k x≠S k y ∧ sep S q cs x y=p x+s y ∧ B (m x) y≠0
  let L:=R.filter (fun x=>decide (test x))
  have iff : ∀x,x∈L ↔ x∈R ∧ test x := by intro x; simp [L]
  have yes {z : Nat} (mz : z∈C) (sz : S k z≠S k y)
      (ez : sep S q cs z y= -p z+s y) (nz : B z y≠0) : m z∈L := by
    obtain ⟨mm,inv⟩:=w.chosen.1.col _ mz
    obtain ⟨sum,eq⟩:=w.paired _ mm
    rw [inv] at sum eq
    refine (iff _).mpr ⟨mm,by rw [eq _ mk];exact sz,?_,by rw [inv];exact nz⟩
    rw [sameSep eq,ez];grind only
  apply Classical.byContradiction
  intro nz
  obtain ⟨x,mx,sink⟩:=ParityAcyclic.sink w.distinct w.chosen
    (S:=L) (fun _ m=>((iff _).mp m).1) ((List.nodup_append.mp w.distinct).1.filter _)
    ⟨m a,yes ma side price nz⟩
  obtain ⟨r,bad,eq,seen⟩:=(iff x).mp mx
  obtain ⟨f,share⟩:=span x r bad eq
  obtain ⟨cm,_,edge⟩:=w.chosen.1.row _ r
  have hm:= (w.paired _ r).2 k mk
  obtain ⟨z,mz,ne,_,diff,n⟩:=w.interfere r md my
    (fun e=>bad (congrArg _ e)) dy _ cm seen f
    (zero _ cm (fun e=>bad (hm.trans e))) edge
    (fun _ m e=>share _ m (congrArg _ e) (.inl e))
  have bz : S k z≠S k y:=fun e=>diff (share _ (w.cols mz) e (.inr ⟨mz,n⟩))
  have orig : A x z≠0:=by rw [zero z mz bz] at diff;grind only
  have t:=yes mz bz (w.visits r my eq mz n orig).2 n
  have inv:=(w.chosen.1.col _ mz).2
  have s:=sink (m z) t (by rw [inv];exact orig)
  exact ne (inv.symm.trans (congrArg m s))

#print axioms sameSep
#print axioms subtract
#print axioms TightTable.interfere
#print axioms TightTable.visits
#print axioms TightTable.silent
end PortChart.Boundary
