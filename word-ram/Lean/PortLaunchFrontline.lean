import PortLaunchGrounded
import ForestNoClock
import BoardPair
namespace PortLaunch
open Lean.Grind ParityCode ParityPrice SinglePortStart ParityBud ParityGrowth
  PortController PortPivot PortEvent PortChart ForestLine.Executable
  PortWeighted ParityGuard ParityDefect
open TensorBlocks (Table)
open ParityPriceRead (Enc)
open ParityPriceDigits (count)
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {y : Ctrl F P} {t : Table} {price : Cmd} {i j : Nat}

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [Field F] [DecidableEq F]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem fullPair {u : Input F P} (even : u.m%2=0) (m : j < grand u) :
    pair j ∈ ordinary u ++ units u := by
  by_cases h : j < count u
  · apply List.mem_append_left
    change pair j ∈ ParityCollision.lines u
    rw [ParityPriceDigits.listed]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
  exact List.mem_append_right _ (memberLaunch u even h m)

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem idleTogether (m : i/2 < grand D.u) (idle : (current D).role i = .idle) :
    2*(i/2) ∈ B D ↔ 2*(i/2)+1 ∈ B D := by
  have no : single (B D) (pair (i/2)) ≠ true := by
    intro yes
    have hit : 2*(i/2) ∈ residual D.u D.d := by
      rw [←singles D.even D.offer]
      exact List.mem_map.mpr ⟨pair (i/2),List.mem_filter.mpr ⟨fullPair D.even m,yes⟩,rfl⟩
    have on : (residual D.u D.d).any (fun k => k/2 == i/2) = true :=
      List.any_eq_true.mpr ⟨_,hit,beq_iff_eq.mpr (by omega)⟩
    simp only [current,cutFreeSearch,on,↓reduceIte] at idle
    contradiction
  by_cases h : 2*(i/2) ∈ B D <;> by_cases g : 2*(i/2)+1 ∈ B D <;>
    simp [single,pair,h,g] at no ⊢

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem idleSum (m : j < grand D.u) :
    atPrice D.u D.x (stamp D) (2*j) + atPrice D.u D.x (stamp D) (2*j+1) =
      pairPrice D.x j + pairPrice D.x j := by
  have p := conserved D.even D.stamped (stamp D) (pair j) (fullPair D.even m)
  have ht : 2*j < span D.u := by have := totalColumns D.u D.even; omega
  have e := valueOf D.sc D.stamped D.even ht
  change pairPrice D.x (2*j/2) = _ at e
  rw [show 2*j/2=j by omega] at e
  rw [e,ParityDecode.cost,show 2*j/2=j by omega,ParityPrice.halves]
  exact p

omit [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem idleCode (m : i/2 < grand D.u) (idle : (current D).role i = .idle) :
    Enc D.sc ((current D).h i + (current D).h (ForestLine.mate i))
      (ParityRoute.code (ParityGrowth.digit (i/2) (ForestLine.coeff (B D) (i/2))) (List.range (grand D.u))) := by
  let k := i/2
  have digitEq : ParityRoute.code (ParityGrowth.digit k (ForestLine.coeff (B D) k))
      (List.range (grand D.u)) = ForestLine.coeff (B D) k * 32^k := by
    rw [List.range_eq_range']
    have hCode := ParityPriceDigits.digit k _ 0 (ForestLine.coeff (B D) k) m; simp only [Nat.zero_add] at hCode; exact hCode
  have sum := idleSum (D:=D) m
  have tagEq := taggedPair D m
  have q := idleTogether m idle
  have e : (current D).h i + (current D).h (ForestLine.mate i) =
      (current D).h (2*k) + (current D).h (2*k+1) := by
    have loc : (i = 2*k ∧ ForestLine.mate i = 2*k+1) ∨
        (i = 2*k+1 ∧ ForestLine.mate i = 2*k) := by
      unfold k ForestLine.mate; omega
    rcases loc with ⟨f,g⟩|⟨f,g⟩
    · rw [g,f]
    rw [g,f,AddCommMonoid.add_comm]
  rw [e,digitEq]
  change Enc D.sc ((if 2*k ∈ B D then -atPrice D.u D.x (stamp D) (2*k)
      else atPrice D.u D.x (stamp D) (2*k)) +
    (if 2*k+1 ∈ B D then -atPrice D.u D.x (stamp D) (2*k+1)
      else atPrice D.u D.x (stamp D) (2*k+1))) _
  rw [Enc,ForestLine.coeff,sign,IntModule.mul_zsmul]
  by_cases h : 2*k ∈ B D
  · rw [ite_eq_left h,ite_eq_left (q.mp h),ite_eq_left h]
    have eq : -atPrice D.u D.x (stamp D) (2*k) + -atPrice D.u D.x (stamp D) (2*k+1) =
        -(pairPrice D.x k+pairPrice D.x k) := by unfold k; grind
    rw [eq]
    change -(pairPrice D.x k+pairPrice D.x k).aux + -(pairPrice D.x k+pairPrice D.x k).aux =
      ((2:Int) * (-1)) • tag D.sc k
    unfold k; grind
  rw [ite_eq_right h,ite_eq_right (fun z => h (q.mpr z)),ite_eq_right h,sum]
  change (pairPrice D.x k+pairPrice D.x k).aux + (pairPrice D.x k+pairPrice D.x k).aux =
    ((2:Int) * 1) • tag D.sc k
  unfold k; grind

theorem launchedAxes (h : Started t price D y) :
    let a := desk D.u D.sc t y
    a.shelf.axes = a.shelf.B ++ a.shelf.N ∧
      (List.range (span D.u)).Perm a.shelf.axes := by
  dsimp only
  rw [shelfRead h]
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.append_nil]
  exact ⟨True.intro,partition D⟩

theorem bankOriented (h : Started t price D y) : (desk D.u D.sc t y).Oriented := by
  let a := desk D.u D.sc t y
  constructor
  · intro i m
    have row : i ∈ a.shelf.B := by
      change i ∈ a.shelf.B ++ [] at m
      simpa only [List.append_nil] using m
    exact decide_eq_true row
  intro i m
  have outsider : i ∉ a.shelf.B := fun b =>
    Shelf.noCross (live h).sparse (List.mem_append_left _ b) m
  exact decide_eq_false outsider

theorem initialPair (h : Started t price D y)
    (m : i ∈ (desk D.u D.sc t y).shelf.axes)
    (idle : (desk D.u D.sc t y).s.g.role i = .idle) :
    (desk D.u D.sc t y).PairReady D.sc i := by
  let a := desk D.u D.sc t y
  have all := (launchedAxes h).2
  have n := List.mem_range.mp (all.mem_iff.mpr m)
  have mom := ForestLine.partner i
  have lim : i/2 < grand D.u := by have := totalColumns D.u D.even; omega
  have b : ForestLine.mate i < span D.u := by have := totalColumns D.u D.even; omega
  refine ⟨m,all.mem_iff.mp (List.mem_range.mpr b),mom.1,
    List.mem_range.mpr lim,rfl,?_,?_⟩
  · change -2 ≤ ForestLine.coeff a.shelf.B (i/2) ∧
      ForestLine.coeff a.shelf.B (i/2) ≤ 2 ∧ ForestLine.coeff a.shelf.B (i/2) ≠ 0
    unfold ForestLine.coeff sign
    split <;> decide
  change (load D.u D.sc y).g.role i = .idle at idle
  rw [roleRead h.fresh.signed] at idle
  change Enc D.sc (read D.u y i + read D.u y (ForestLine.mate i))
    (ParityRoute.code (ParityGrowth.digit (i/2)
      (ForestLine.coeff (phase2 D.u (bid D.u D.sc y)).B (i/2))) (List.range (grand D.u)))
  rw [readExact h.fresh.signed n,readExact h.fresh.signed b,exactBid h.fresh.signed]
  exact idleCode lim idle

def frontline (u : Input F P) (sc : Scalars P) (t : Table) (y : Ctrl F P) :
    Frontline F P := ⟨desk u sc t y,fun _ => none,Desk.pairRoster⟩

theorem atLaunch (h : Started t price D y) :
    (frontline D.u D.sc t y).Ready D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) := by
  refine ⟨live h,bankOriented h,grounded h,?_,?_⟩
  · intro i r _ e; contradiction
  intro i m idle
  have ok := initialPair h m idle
  refine ⟨ok.sleeping,.inl rfl,?_⟩
  have axes := (launchedAxes h).1
  change (desk D.u D.sc t y).Lone (i/2)
  refine ⟨i,axes ▸ ok.axis,axes ▸ ok.mate,?_⟩
  intro j _
  change j/2 = i/2 ↔ j = i ∨ j = ForestLine.mate i
  unfold ForestLine.mate
  omega

theorem noClock (h : Started t price D y) :
    let s := frontline D.u D.sc t y
    Frontline.Verified s s.run D.sc (normalized D.u) D.u.rows
      (ends (ordinary D.u ++ units D.u)) ∧
    s.run.scans ≤ 2*span D.u+2 ∧ s.run.last.width ≤ 5*span D.u+2 ∧
      s.run.queries ≤ (2*span D.u+2)*(5*span D.u+2) := by
  let s := frontline D.u D.sc t y
  have n : s.width = span D.u := ((launchedAxes h).2.length_eq.symm).trans List.length_range
  exact ⟨(atLaunch h).runs,by simpa only [n] using (show s.run.scans ≤ 2*s.width+2 ∧
    s.run.last.width ≤ 5*s.width+2 ∧ s.run.queries ≤ (2*s.width+2)*(5*s.width+2) from
    (atLaunch h).measured)⟩

#print axioms fullPair
#print axioms idleTogether
#print axioms idleSum
#print axioms idleCode
#print axioms launchedAxes
#print axioms bankOriented
#print axioms initialPair
#print axioms atLaunch
#print axioms noClock
end PortLaunch
