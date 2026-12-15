import WordInteriorCases
import WordPriceSolve
namespace WordRelative.Signed
open Lean.Grind ParityCode ParityPrice ParityBud ParityGuard
  ForestLine.Executable BoardWalk PortChart.Exit
open PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open ParityDefect (single)
open PortController (grand tagged)
open ParityPriceRead (Enc)
open ParityRoute (code)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open ForestLine (coeff)
open ParityGrowth (digit sign)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j l k : Nat} {B : List Nat} {z : Disc} {routes : Nat→List Nat}
  {storage : Nat→Nat→List Nat}

theorem tipTag (v : Bearings sc u B w k z) :
    ∃ f,Tagged sc (List.range (grand u)) (w.p (tip w k)) f ∧ ∀ l,-4≤f l ∧ f l≤4 := by
  have u := negative v.total
  rw [show - -(w.p (tip w k)+w.p (tip w k))=w.p (tip w k)+w.p (tip w k) by grind only] at u
  refine ⟨_,u,?_⟩
  intro l
  have := v.chart.signs l
  rcases v.chart.span l with h|h|h <;> omega

def paid (z : Disc) (j l : Nat) :=
  z.wheel.total l + -(z.wheel.side j true l+z.wheel.side j true l)

theorem sideTag (v : Bearings sc u B w k z)
    (use : z.wheel.use j) (fee : Charge u w k z sc j i) :
    Tagged sc (List.range (grand u)) (w.p i) (paid z j) ∧
    ∀ l,-4≤paid z j l ∧ paid z j l≤4 := by
  have u := joined v.total (negative (joined fee fee))
  rw [show -(w.p (tip w k)+w.p (tip w k)) + -(-w.p i-w.p (tip w k)+(-w.p i-w.p (tip w k)))=
      w.p i+w.p i by grind only] at u
  refine ⟨u,?_⟩
  intro l
  have := v.chart.signs l
  have q : z.wheel.side j true l=0 ∨ z.wheel.side j true l=coeff B l :=
    by by_cases h : z.wheel.side j true l=0;exact .inl h;exact .inr (v.chart.rule.digits _ use _ _ h).2.2
  unfold paid
  rcases v.chart.span l with h|h|h <;> omega

theorem sumTag (a : RoundInvariant sc u s w routes storage)
    (b : l<grand u) (quiet : single s.desk.shelf.B (pair l)=false) :
    Enc sc (w.p (2*l)+w.p (2*l+1))
      (code (digit l (coeff s.desk.shelf.B l)) (List.range (grand u))) := by
  have st := a.mounted.st
  have bit (i) (mi : i∈ends (graph u)) : i∈s.desk.shelf.rows ↔ i∈s.desk.shelf.B := by
    have flag := st.escrow.flag st.armed.ready.table st.armed.ready.side mi
    rw [rowBit st.armed.ready.side (WordSize.realAxis st mi),←flag,decide_eq_true_eq]
  have m := PortLaunch.fullPair a.even b
  have p := st.escrow.ff _ m
  obtain ⟨x,y⟩ := bothEnds m
  simp only [ParityPivotDual.col,bit _ x,bit _ y] at p
  have q : 2*l ∈ s.desk.shelf.B ↔ 2*l+1 ∈ s.desk.shelf.B := by
    by_cases h : 2*l∈s.desk.shelf.B <;> by_cases z : 2*l+1∈s.desk.shelf.B <;>
      simp [single,pair,h,z] at quiet ⊢
  have dig : code (digit l (coeff s.desk.shelf.B l)) (List.range (grand u)) = coeff s.desk.shelf.B l * 32^l := by
    rw [List.range_eq_range']
    have hCode := ParityPriceDigits.digit l _ 0 (coeff s.desk.shelf.B l) b
    simp only [Nat.zero_add] at hCode
    exact hCode
  rw [dig,Enc,ForestLine.coeff,ParityGrowth.sign,IntModule.mul_zsmul]
  change (if 2*l∈s.desk.shelf.B then -w.p (2*l) else w.p (2*l))+
    (if 2*l+1∈s.desk.shelf.B then -w.p (2*l+1) else w.p (2*l+1))=tagged sc u (pair l) at p
  have qr : (tagged sc u (pair l)).aux = tag sc l := by
    simp only [tagged,pair,show 2*l/2=l by omega]
  by_cases h : 2*l∈s.desk.shelf.B
  · rw [ite_eq_left h,ite_eq_left (q.mp h)] at p
    rw [ite_eq_left h]
    have e : w.p (2*l)+w.p (2*l+1)= -tagged sc u (pair l) := by grind
    rw [e]
    change -(tagged sc u (pair l)).aux + -(tagged sc u (pair l)).aux =
      ((2:Int)*(-1)) • tag sc l
    grind
  rw [ite_eq_right h,ite_eq_right (fun z=>h (q.mpr z))] at p
  rw [ite_eq_right h,p]
  change (tagged sc u (pair l)).aux + (tagged sc u (pair l)).aux =
      ((2:Int)*1) • tag sc l
  grind



theorem plainTag (a : RoundInvariant sc u s w routes storage)
    (v : Bearings sc u s.desk.shelf.B w k z)
    (p : Gauge.Plain u w k l) (quiet : single s.desk.shelf.B (pair l)=false)
    (b : l<grand u) (either : i=2*l ∨ i=2*l+1) :
    ∃ f,Tagged sc (List.range (grand u)) (w.p i) f ∧ ∀ j,-4≤f j ∧ f j≤4 := by
  obtain ⟨use,loc,fee⟩ := v.plain _ p
  obtain ⟨f,h⟩ := sideTag v use fee
  by_cases eq : i=point l (!z.parity l)
  · rw [eq]; exact ⟨_,f,h⟩
  have sums := sumTag a b quiet
  have c := joined (joined sums sums) (negative f)
  have t : w.p (2*l)+w.p (2*l+1)=w.p i+w.p (point l (!z.parity l)) := by
    unfold point at eq ⊢
    split at eq <;> simp_all only [ite_true] <;> grind only
  rw [t,show w.p i+w.p (point l (!z.parity l)) + (w.p i+w.p (point l (!z.parity l))) +
    -(w.p (point l (!z.parity l))+w.p (point l (!z.parity l))) = w.p i+w.p i by grind only] at c
  refine ⟨_,c,?_⟩
  intro j
  by_cases e : j=l
  · subst j
    have off := v.chart.rule.blanks _ use true l ((loc l).mpr rfl)
    have g := v.chart.signs l
    simp only [digit,ite_true,paid,off]
    rcases v.chart.span l with i|i|i <;> omega
  simp only [digit,ite_eq_right e]
  have r := h j
  omega

theorem interiorTag (a : RoundInvariant sc u s w routes storage)
    (m : i∈s.desk.shelf.axes) (on : ∃k∈w.cs,w.sets k i=true) :
    ∃ f, Tagged sc (List.range (grand u)) (w.p i) f ∧ ∀ l, -4 ≤ f l ∧ f l ≤ 4 := by
  rcases classify a m on with ⟨k,mk,rfl⟩|⟨k,mk,j,child,rfl⟩|⟨k,mk,l,p,q,b,e⟩
  · obtain ⟨_,v⟩ := a.folios.indexed k mk
    exact tipTag v.fact
  · obtain ⟨_,v⟩ := a.folios.indexed k mk
    obtain ⟨use,_,fee⟩ := v.fact.marked _ child
    exact ⟨_,sideTag v.fact use fee⟩
  obtain ⟨_,v⟩ := a.folios.indexed k mk
  exact plainTag a v.fact p q b e

#print axioms interiorTag
end WordRelative.Signed

