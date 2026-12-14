import PortChartRackMute

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
   ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
open ForestLine (Touch)
variable {F P : Type} {u : Input F P} {a : Desk F P} {s : Frontline F P}
  {mark : Nat → Option Nat} {w : Books P} {i j x y k : Nat} {d : Diary}
  {L H : List Nat}


variable {r t b : Nat} {c : Cutout} {xs : Nat→List Nat}

open SinglePortStart PortController ParityDefect
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] {sc : Scalars P}
  {z : Frontline F P} {v : Books P} {n m l : Nat}

variable [LT P] [Std.LawfulOrderLT P] {h : Harvest F P}
open ParityPivotDual (col)
variable {g : ForestLine.Executable.Shelf F}

open ParityPriceRead (Enc)
open ParityGrowth (sign)
open ForestLine (coeff mate)
variable {e : Nat×Nat} {t : Nat}

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Vault.realRow (v : Vault sc u g w) (m : i∈ends (graph u)) : i∈g.rows ↔ i∈g.B := by
  have p := v.grounded.part.subset m
  have no : i∉g.D := by
    intro hd
    have split := (List.nodup_append.mp (v.layout.order.nodup_iff.mp v.grounded.sparse.1)).2.2
    have x : i∈ends w.ds := by
      apply (split_dummy w.ds).mem_iff.mp
      rw [←v.layout.1]
      exact List.mem_append_left _ hd
    exact split _ p _ x rfl
  rw [ForestLine.Executable.Shelf.rows,List.mem_append,or_iff_left no]

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P] in
theorem Vault.ordinary (v : Vault sc u g w) (even : u.m%2=0) (m : i/2 < grand u)
    (idle : single g.B (pair (i/2))=false) :
    Enc sc (w.p i+w.p (mate i))
      (ParityRoute.code (ParityGrowth.digit (i/2) (coeff g.B (i/2))) (List.range (grand u))) := by
  let k := i/2
  have digitEq : ParityRoute.code (ParityGrowth.digit k (coeff g.B k))
      (List.range (grand u)) = coeff g.B k * 32^k := by
    rw [List.range_eq_range']
    have hCode := ParityPriceDigits.digit k _ 0 (coeff g.B k) m
    simp only [Nat.zero_add] at hCode
    exact hCode
  have mm : pair k∈graph u := PortLaunch.fullPair even m
  have p := v.ff _ mm
  obtain ⟨l,r⟩ := bothEnds mm
  simp only [col,v.realRow l,v.realRow r] at p
  have q : 2*k ∈ g.B ↔ 2*k+1 ∈ g.B := by
    unfold k
    by_cases h : 2*(i/2)∈g.B <;> by_cases z : 2*(i/2)+1∈g.B <;>
      simp [single,pair,h,z] at idle ⊢
  have total : w.p i+w.p (mate i) = w.p (2*k)+w.p (2*k+1) := by
    have loc : (i=2*k ∧ mate i=2*k+1) ∨ (i=2*k+1 ∧ mate i=2*k) := by
      unfold k mate;omega
    rcases loc with ⟨e,f⟩|⟨e,f⟩
    · rw [f,e]
    rw [f,e,AddCommMonoid.add_comm]
  rw [total,digitEq,Enc,ForestLine.coeff,sign,IntModule.mul_zsmul]
  change (if 2*k∈g.B then -w.p (2*k) else w.p (2*k))+
    (if 2*k+1∈g.B then -w.p (2*k+1) else w.p (2*k+1))=tagged sc u (pair k) at p
  have qr : (tagged sc u (pair k)).aux = tag sc k := by
    simp only [tagged,pair,show 2*k/2=k by omega]
  by_cases h : 2*k∈g.B
  · rw [ite_eq_left h,ite_eq_left (q.mp h)] at p
    rw [ite_eq_left h]
    have e : w.p (2*k)+w.p (2*k+1)= -tagged sc u (pair k) := by grind
    rw [e]
    change -(tagged sc u (pair k)).aux + -(tagged sc u (pair k)).aux =
      ((2:Int)*(-1)) • tag sc k
    grind
  rw [ite_eq_right h,ite_eq_right (fun z=>h (q.mpr z))] at p
  rw [ite_eq_right h,p]
  change (tagged sc u (pair k)).aux + (tagged sc u (pair k)).aux =
      ((2:Int)*1) • tag sc k
  grind

/-- An unsolved pair carries its original perturbation and retains
the completely isolated second column. -/
def Residual (sc : Scalars P) (u : Input F P) (g : ForestLine.Executable.Shelf F)
    (w : Books P) (origin : Lex P) :=
  ∀ e∈graph u,single g.B e=true →
    (∀ k∈w.cs,w.sets k e.1=false) ∧ e.2∉g.B ∧ (∀ i,g.M i e.2=0) ∧
      ∀ i,i=e.1 ∨ i=e.2 → Enc sc (w.p i-origin)
        (ParityRoute.code (ForestPlain.piece g.B i) (List.range (grand u)))

def Roots (sc : Scalars P) (u : Input F P) (s : Frontline F P) :=
  ∀ e∈graph u,single s.desk.shelf.B e=true → e.2∉s.desk.shelf.B ∧
    ∀ i,i=e.1 ∨ i=e.2 → Enc sc (s.desk.s.g.h i-s.desk.s.origin)
      (ParityRoute.code (ForestPlain.piece s.desk.shelf.B i) (List.range (grand u)))

#print axioms Vault.realRow
#print axioms Vault.ordinary
end PortChart.Exit
