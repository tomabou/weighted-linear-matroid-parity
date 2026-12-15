import BoardPageTariff
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open ForestLine (Touch)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7100
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y : Nat} {L : List Nat}

open PortPivot ParityLayout ParityBridge
namespace Slice.Counter
open Reopen.Gauge.Spine
variable {X Y R : List Nat} {es : List (Nat×Nat)} {g : Tray F}
  (v : Vault sc u g w) (m : k∈w.cs)
  (sheet : Panel g w X Y R)
  (path : Thread g w X Y es)
  (me : (x,y)∈es ∨ (y,x)∈es)
  (on : w.sets k x=true) (away : w.sets k y=false)



omit [Field F] [DecidableEq F] [LT P] [Std.LawfulOrderLT P] [Std.IsLinearOrder P] [OrderedAdd P]
  [IntModule P] [DecidableEq P] [LE P] [DecidableLE P] in
theorem crosses {S : Nat→Bool} (single : ParityBud.crosses S es=1) :
    ∃ x y, ((x,y)∈es ∨ (y,x)∈es) ∧ S x=true ∧ S y=false := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    rw [ParityBud.crosses] at single
    by_cases same : S i=S j
    · rw [ite_eq_left same,Nat.zero_add] at single
      obtain ⟨x,y,q,t,f⟩ := ih single
      exact ⟨x,y,q.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _),t,f⟩
    cases a : S i <;> cases b : S j
    · exact False.elim (same (a.trans b.symm))
    · exact ⟨j,i,.inr List.mem_cons_self,b,a⟩
    · exact ⟨i,j,.inl List.mem_cons_self,a,b⟩
    exact False.elim (same (a.trans b.symm))

theorem single {S : Nat→Bool} (one : ParityBud.crosses S es=1)
    (q : (x,y)∈es ∨ (y,x)∈es) (tx : S x=true) (fy : S y=false)
    (r : (i,j)∈es ∨ (j,i)∈es) (ti : S i=true) (fj : S j=false) : x=i ∧ y=j := by
  have ne : S x≠S y := by simp [tx,fy]
  have diff : S i≠S j := by simp [ti,fj]
  have limit : ParityBud.crosses S es≤1 := Nat.le_of_eq one
  rcases q with q|q <;> rcases r with r|r
  · have eq := uniqueCross limit q r ne diff
    exact Prod.mk.inj eq
  · have eq := Prod.mk.inj (uniqueCross limit q r ne diff.symm)
    exact False.elim (Bool.false_ne_true (fj.symm.trans (eq.1 ▸ tx)))
  · have eq := Prod.mk.inj (uniqueCross limit q r ne.symm diff)
    exact False.elim (Bool.false_ne_true (fy.symm.trans (eq.1.symm ▸ ti)))
  exact (Prod.mk.inj (uniqueCross limit q r ne.symm diff.symm)).symm

include v m path me on away
theorem localTerm (e : Nat×Nat) (q : e∈es) :
    sep w.sets (tariff w k) w.cs e.1 e.2 =
    localPay w k e.1+localPay w k e.2+
      (if w.sets k e.1=w.sets k e.2 then 0 else Reopen.Gauge.start w k-H w x) := by
  by_cases h : w.sets k e.1=w.sets k e.2
  · rw [ite_eq_left h,localEq v m h,path.tight _ q,localPay,localPay,h]
    split <;> grind only
  rw [ite_eq_right h]
  obtain ⟨i,j⟩ := e
  change w.sets k i≠w.sets k j at h
  have rate := adjustment v m on away
  cases a : w.sets k i <;> cases b : w.sets k j
  · exact False.elim (h (a.trans b.symm))
  · obtain ⟨rfl,rfl⟩ := single (path.once _ m) me on away (.inr q) b a
    simp only [localPay,away,on,Bool.false_eq_true,↓reduceIte]
    rw [ParityTight.sep_symm,rate];grind only
  · obtain ⟨rfl,rfl⟩ := single (path.once _ m) me on away (.inl q) a b
    simp only [localPay,away,on,Bool.false_eq_true,↓reduceIte]
    rw [rate];grind only
  exact False.elim (h (a.trans b.symm))

include sheet
theorem terminalPrice :
    H w x-Reopen.Gauge.start w k=price w.p (R.filter (w.sets k)) := by
  let fee := tariff w k
  let p := localPay w k
  let Q := sep w.sets fee w.cs
  let T := fun i j=>p i+p j
  have correction := OldCross.costCorrection Q T (w.sets k) (Reopen.Gauge.start w k-H w x)
    es (localTerm v m path me on away)
  have total : cost T es=price p (ends es) := ParityTight.eq_edges p T (fun _ _=>rfl)
  have charge : price p (ends w.ds) = price fee w.cs :=
    ParityOptimal.dummy_price _ _ _ _ (fun _ _=>rfl)
  have original : cost Q es=price fee w.cs := Spine.bill _ _ _ path.once
  have real : price p R=price w.p (R.filter (w.sets k)) := masked _ _ _
  rw [original,total,price_perm _ (path.use.1.trans sheet.axes),ParityOptimal.price_append,
    charge,real,path.once k m,copies,copies] at correction
  grind only

#print axioms crosses
#print axioms single

end Slice.Counter


#print axioms Slice.Counter.terminalPrice
end PortChart.Exit
