import BoardPageTangent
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



include v m
theorem already : tariff w k k=w.p (tip w k) := by
  have diff := (v.own _ m _ m).mpr rfl
  unfold tariff localPay tip
  cases a : w.sets k (w.link k).1 <;> cases b : w.sets k (w.link k).2 <;> grind only

theorem skipped (n : l∈w.cs) (ne : k≠l) (paid : tariff w k l≠0)
    (miss : w.sets k y=false) : w.sets l y=false := by
  have eq : w.sets k (w.link l).1=w.sets k (w.link l).2 :=
    Classical.byContradiction (fun z=>ne ((v.own _ m _ n).mp z))
  have yes : w.sets k (w.link l).1=true := by
    apply Classical.byContradiction
    intro t
    apply paid
    rw [tariff,localPay,localPay,←eq,ite_eq_right t,ite_eq_right t]
    grind only
  have t : w.sets k (tip w l)=true := by
    rw [tip]
    split
    · exact yes
    exact eq.symm.trans yes
  exact Bool.eq_false_iff.mpr fun hi=>
    Bool.false_ne_true (miss.symm.trans ((Docket.vault v).below n m t _ hi))

include on away
theorem across : sep w.sets (tariff w k) w.cs x y=
    sep w.sets (tariff w k) w.cs (tip w k) x+w.p (tip w k) := by
  suffices ∀L,L⊆w.cs→L.Nodup→sep w.sets (tariff w k) L x y=
      sep w.sets (tariff w k) L (tip w k) x+(if k∈L then w.p (tip w k) else 0) by
    rw [this _ (fun _ mt=>mt) v.unique,ite_eq_left m]
  intro L
  induction L with
  | nil => intro _ _;simp [sep];grind only
  | cons l L ih =>
    intro sub nd
    obtain ⟨missing,left⟩ := List.nodup_cons.mp nd
    rw [sep,sep,ih (fun _ ml=>sub (List.mem_cons_of_mem _ ml)) left]
    by_cases eq : k=l
    · subst l
      rw [ite_eq_right missing,ite_eq_left List.mem_cons_self,already v m,on,away,
        (exclusive v m).2,ite_eq_left rfl,ite_eq_right (by decide : true≠false)]
      grind only
    have n := sub List.mem_cons_self
    simp only [List.mem_cons,or_iff_right eq]
    by_cases empty : tariff w k l=0
    · simp only [empty,ite_self]
      grind only
    have out := skipped v m n eq empty away
    have budOut := skipped v m n eq empty (exclusive v m).1
    have tipOut := (Reopen.shared v m n eq).symm.trans budOut
    rw [out,tipOut]
    cases val : w.sets l x <;> grind only

theorem adjustment :
    sep w.sets (tariff w k) w.cs x y=w.p x+(Reopen.Gauge.start w k-H w x) := by
  have z := Docket.vault v
  rw [across v m on away,localEq v m ((exclusive v m).2.trans on.symm),
    ite_eq_left (exclusive v m).2,z.inside m on,←z.fromTip m]
  change _-depths w (tip w k)+_=
    _+(w.p (tip w k)-depths w (tip w k)-(w.p x-depths w x))
  grind only

end Slice.Counter


#print axioms Slice.Counter.adjustment
end PortChart.Exit
