import PortChartClosedPrice
import PortChartOccupied

/-! The actual exchanged real pairs carry a signed subset code with the
old basis signs, and the post basis reverses exactly those signs inside
each touched cut. The cancellation is on exact Lex auxiliary values. -/
namespace PortChartClosedPrice
open Lean.Grind ParityCode ParityPrice ParityBud
open PortChart.Exit (graph)
open PortController (tagged grand)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {p : Nat→Lex P} {L : List Nat}

theorem codeDouble (f : Nat→Int) (ls : List Nat) :
    ParityRoute.code (fun k=>2*f k) ls=2*ParityRoute.code f ls := by
  induction ls with
  | nil => rfl
  | cons i l ih =>
    simp only [ParityRoute.code,ih]
    omega

theorem encoded [Field F] (even : u.m%2=0) (nd : L.Nodup)
    (inside : L⊆ends (graph u))
    (whole : ∀ e∈graph u,e.1∈L ↔ e.2∈L) (a : Nat→Int)
    (eval : ∀ i<grand u, 2*i∈L →
      (p (2*i)+p (2*i+1)).aux=(32^i*a i) • sc.unitW) :
    ParityPriceRead.Enc sc (price p L)
      (ParityRoute.code (fun i=>if 2*i∈L then 2*a i else 0) (List.range (grand u))) := by
  let on := fun k=>decide (2*k∈L)
  let W := fun k=>p (2*k)+p (2*k+1)
  let g := fun k=>if on k then W k else 0
  let f := fun k=>if on k then a k else 0
  have proofSum : price p L=price g (List.range (grand u)) := by
    rw [price_perm p (pairMask even nd inside whole),singles,mask]
  have points (k : Nat) (h : k∈List.range' 0 (grand u)) : (g k).aux=(32^k*f k) • sc.unitW := by
    have hk : k<grand u := by simpa using h
    by_cases m : 2*k∈L
    · have yes : on k=true := decide_eq_true m
      simpa only [g,f,yes,ite_true,W] using eval k hk m
    have no : on k=false := decide_eq_false m
    simp only [g,f,no,Bool.false_eq_true,ite_false,Int.mul_zero,IntModule.zero_zsmul]
    rfl
  have value := evalCode (sc:=sc) f g 0 (grand u) points
  rw [←List.range_eq_range',Int.pow_zero,Int.one_mul,←proofSum] at value
  have eq : (fun i=>if 2*i∈L then 2*a i else 0)=(fun i=>2*f i) := by
    funext i
    by_cases m : 2*i∈L <;> simp [f,on,m]
  change (price p L).aux+(price p L).aux=_
  rw [value,eq,codeDouble,show (2:Int)*ParityRoute.code f (List.range (grand u)) =
    ParityRoute.code f (List.range (grand u))+ParityRoute.code f (List.range (grand u)) by omega,
    IntModule.add_zsmul]

#print axioms encoded
end PortChartClosedPrice

namespace PortChart.Exit
open Lean.Grind ParityCode ParityMachine ParityPrice ParityBud ParityBR ParityBridge
open ParityDefect (toggle)
open ParityGrowth (sign)
open PortController (tagged grand)
open ForestLine.Executable
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {s : Frontline F P} {w : Books P} {sc : Scalars P} {h : Harvest F P} {k : Nat}

def Harvest.shiftDigits (h : Harvest F P) (k i : Nat) :=
  if 2*i∈h.cutReal k then ForestLine.coeff h.board.B i else 0

theorem Harvest.Sound.shiftEnc (a : h.Sound sc u s w) (mk : k∈h.board.cs) :
    ParityPriceRead.Enc sc (price h.board.a (h.cutReal k))
      (ParityRoute.code (h.shiftDigits k) (List.range (grand u))) := by
  have nd : (h.board.R++h.board.Z).Nodup :=
    ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).nodup a.exact.2.2.2.1
  apply PortChartClosedPrice.encoded (a:=fun i=>sign h.board.B (2*i)) a.phase.even
    (List.filter_sublist.nodup nd) (fun _ x=>(a.selectedReal.mp (List.mem_filter.mp x).1).1)
    (fun _ me=>a.closedPairs mk me)
  intro i cap hit
  let e := pair i
  have eon : e∈graph u := PortChartClosedPrice.pairOn a.phase.even cap
  have both := a.closedPairs mk eon
  have fits : e.1∈h.cutReal k := hit
  have other := both.mp fits
  have z1 := (List.mem_filter.mp fits).1
  have z2 := (List.mem_filter.mp other).1
  have flip₁ := a.flipped z1
  have flip₂ := a.flipped z2
  have ff := a.df1 _ eon
  have normal := notSplit (a.interiorPair mk eon (List.mem_filter.mp fits).2).2.2
  have old : e.1∈h.board.rows ↔ e.1∉h.board.B := by
    rw [←(rackRows h.board).mem_iff,a.vault.realRow (bothEnds eon).1]
    change e.1∈h.board.B' ↔ e.1∉h.board.B
    have j := toggle a.annotation.plan.labels e.1
    change decide (e.1∈h.board.B') = (decide (e.1∈h.board.B) ^^ decide (e.1∈h.board.R++h.board.Z)) at j
    rw [decide_eq_true z1] at j
    by_cases pre : e.1∈h.board.B <;> by_cases post : e.1∈h.board.B' <;> simp [pre,post] at j ⊢
  have rowSame : e.1∈h.board.rows ↔ e.2∈h.board.rows :=
    (rackRows h.board).mem_iff.symm.trans ((a.vault.realRow (bothEnds eon).1).trans
      (normal.trans ((a.vault.realRow (bothEnds eon).2).symm.trans (rackRows h.board).mem_iff)))
  have just : (tagged sc u e).aux=tag sc i := by
    simp only [tagged,e,ParityCode.pair,show 2*i/2=i by omega]
  change (h.board.a e.1+h.board.a e.2).aux=(32^i*sign h.board.B e.1) • sc.unitW
  by_cases m : e.1∈h.board.B
  · have n₁ : e.1∉h.board.rows := fun rw=>old.mp rw m
    have n₂ : e.2∉h.board.rows := fun rw=>n₁ (rowSame.mpr rw)
    simp only [ParityPivotDual.col,ite_eq_right n₁,ite_eq_right n₂,flip₁,flip₂] at ff
    have v : h.board.a e.1+h.board.a e.2= -tagged sc u e := by grind
    rw [v,sign,ite_eq_left m]
    change -(tagged sc u e).aux=_
    rw [just,tag,Int.mul_neg,Int.mul_one,IntModule.neg_zsmul]
  · have n₁ := old.mpr m
    have n₂ := rowSame.mp n₁
    simp only [ParityPivotDual.col,ite_eq_left n₁,ite_eq_left n₂,flip₁,flip₂] at ff
    have v : h.board.a e.1+h.board.a e.2=tagged sc u e := by grind
    rw [v,just,tag,sign,ite_eq_right m,Int.mul_one]

theorem Harvest.Sound.shiftTurn (a : h.Sound sc u s w) {i : Nat}
    (on : 2*i∈ends (graph u)) (inner : h.ledger.sets k (2*i)=true) :
    ForestLine.coeff h.board.B' i =
      if h.shiftDigits k i=0 then ForestLine.coeff h.board.B i else -ForestLine.coeff h.board.B i := by
  have z : h.board.zones k (2*i)=true := (a.realZone on).trans inner
  have valid : 2*i∈h.cutReal k ↔ 2*i∈h.board.R++h.board.Z := by simp [Harvest.cutReal,z]
  have t := toggle a.annotation.plan.labels (2*i)
  change decide (2*i∈h.board.B') = (decide (2*i∈h.board.B) ^^ decide (2*i∈h.board.R++h.board.Z)) at t
  unfold Harvest.shiftDigits ForestLine.coeff
  by_cases chosen : 2*i∈h.cutReal k
  · have sel := valid.mp chosen
    rw [ite_eq_left chosen]
    rw [decide_eq_true sel] at t
    by_cases old : 2*i∈h.board.B
    · have new : 2*i∉h.board.B' := of_decide_eq_false (by simpa [old] using t)
      simp [sign,old,new]
    · have new : 2*i∈h.board.B' := of_decide_eq_true (by simpa [old] using t)
      simp [sign,old,new]
  · have ns := fun m => chosen (valid.mpr m)
    rw [ite_eq_right chosen,ite_eq_left rfl]
    rw [decide_eq_false ns] at t
    have new : 2*i∈h.board.B' ↔ 2*i∈h.board.B := by
      by_cases pre : 2*i∈h.board.B <;> by_cases post : 2*i∈h.board.B' <;> simp [pre,post] at t ⊢
    simp [sign,new]

theorem Harvest.Sound.shiftUsed (a : h.Sound sc u s w) {i : Nat}
    (nonzero : h.shiftDigits k i≠0) :
    h.ledger.sets k (2*i)=true ∧ i∈List.range (grand u) ∧
      h.shiftDigits k i=ForestLine.coeff h.board.B i := by
  have chosen : 2*i∈h.cutReal k := by
    apply Classical.byContradiction
    intro no
    exact nonzero (ite_eq_right no)
  obtain ⟨on,ins⟩ := List.mem_filter.mp chosen
  have full := (a.selectedReal.mp on).1
  have hi := full
  rw [graph,PortController.fullLabels u a.phase.even,←PortController.totalColumns u a.phase.even,
    List.mem_range] at hi
  exact ⟨(a.realZone full).symm.trans ins,List.mem_range.mpr (by omega),ite_eq_left chosen⟩

theorem Harvest.Sound.shiftThin (a : h.Sound sc u s w) :
    PortChartRebase.Thin (List.range (grand u)) (ForestLine.coeff h.board.B)
      (fun i=>h.ledger.sets k (2*i)=true) (h.shiftDigits k) :=
  fun _ nonzero=>a.shiftUsed nonzero

#print axioms Harvest.Sound.shiftThin
#print axioms Harvest.Sound.shiftEnc
#print axioms Harvest.Sound.shiftTurn
end PortChart.Exit
