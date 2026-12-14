import PortEpochBand
import PortRefreshPlan
/-! Charging each unary seek by the physical width. Only endpoint prices
are read, from P+2*i+1 and P+2*e+1. No access to any historical chart. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop hopRun jumped)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
variable {a : Desk F P}

theorem Print.step (h : Print x y L A B) (lo : 128≤x.index 23) :
    128≤y.index 23 := by rw [h.endAt];omega

theorem Print.keepLow (h : Print x y L 11 35) (lo : 128≤x.index 23)
    (i : Nat) (fixed : i<11 ∨ 35≤i) (bound : i<128) :
    y.index i=x.index i := h.low lo _ bound (by omega) (by omega) fixed

theorem shift (sc : Scalars P) (u : Input F P) (x : Ctrl F P) (d s k : Nat)
    (ds : d≠s) (d₀ : 11<d) (s₀ : s≠11) :
    ∃ y, Runs sc u (hop d s k) x y (x.index s*(k+3)+2) ∧
    y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
    y.index d=x.index d+x.index s*k ∧ ∀ j,j≠d→j≠11→y.index j=x.index j := by
  refine ⟨_,hopRun sc u x d s k ds (by omega) s₀,rfl,rfl,rfl,?_,?_⟩
  · unfold jumped;rw [set_ne _ _ (by omega),set_eq]
  · intro j e f
    unfold jumped;rw [set_ne _ _ f,set_ne _ _ e]

def priceSeek : Cmd :=
  block [.mov 13 43,.mov 28 41,.inc 28,.mov 29 41,.inc 29] ;;ₚ
  hop 28 21 2 ;;ₚ hop 29 24 2 ;;ₚ
  block [.addW (.reg 10) (.ptr 28) (.ptr 29),.addW (.reg 10) (.reg 10) (.reg 10)]

def amount (a : Desk F P) (i : Nat) :=
  let d:=(a.s.g.h i).aux+(a.s.g.h (a.s.entry i)).aux
  d+d

theorem priceRun (sc : Scalars P) (u : Input F P)
    (sender : x.index 21=i) (gate : x.index 24=a.s.entry i)
    (cnt : x.index 43=grand u)
    (si : i<N) (se : a.s.entry i<N)
    (left : x.value (x.index 41+2*i+1)=(a.s.g.h i).aux)
    (right : x.value (x.index 41+2*(a.s.entry i)+1)=(a.s.g.h (a.s.entry i)).aux) :
    ∃ y, Runs sc u priceSeek x y (10*N+11) ∧ Print x y [] 11 35 ∧
    y.index 26=x.index 26 ∧ y.index 13=grand u ∧ y.value 10=amount a i := by
  let args : List Atom := [.mov 13 43,.mov 28 41,.inc 28,.mov 29 41,.inc 29]
  let v:=after sc x args
  obtain ⟨w,l,lv,lf,lr,m,p⟩:=shift sc u v 28 21 2 (by decide) (by decide) (by decide)
  obtain ⟨z,r,rv,rf,rr,k,q⟩:=shift sc u w 29 24 2 (by decide) (by decide) (by decide)
  have s : v.index 21=i:=sender
  have e : w.index 24=a.s.entry i:=(p 24 (by decide) (by decide)).trans gate
  have vi : z.index 28=x.index 41+2*i+1 := by
    rw [q _ (by decide) (by decide),m,s]
    change x.index 41+1+i*2=_
    omega
  have ve : z.index 29=x.index 41+2*(a.s.entry i)+1 := by
    rw [k,e,p _ (by decide) (by decide)]
    change x.index 41+1+a.s.entry i*2=_
    omega
  have vu : z.value=x.value:=rv.trans lv
  let add : List Atom := [.addW (.reg 10) (.ptr 28) (.ptr 29),
    .addW (.reg 10) (.reg 10) (.reg 10)]
  let y:=after sc z add
  have ac:=localsOnly sc x args (A:=11) (B:=35) (by decide)
  have aligned:=localsOnly sc z add (A:=11) (B:=35) (by decide)
  have tmp (j : Nat) (valid : j<11 ∨ 35≤j ∨ j=22 ∨ j=23 ∨ j=26 ∨ j=13) :
      y.index j=v.index j := by
    change z.index j=_
    rw [q j (by omega) (by omega),p j (by omega) (by omega)]
  refine ⟨y,((straight sc u x args).seq (l.seq (r.seq (straight sc u z add)))).mono ?_,
    Print.empty ⟨rf.trans lf,rr.trans lr,?_⟩ ?_,tmp 26 (by omega),
    (tmp 13 (by omega)).trans cnt,?_⟩
  · change 5+(v.index 21*(2+3)+2+(w.index 24*(2+3)+2+2))≤_
    omega
  · intro j d
    exact (aligned.prices _ d).trans (congrFun vu j)
  · intro j h
    rw [tmp j (by omega)]
    by_cases n : j=22
    · subst j;rfl
    by_cases d : j=23
    · subst j;rfl
    exact ac.keep j n d (by omega) (by simp [ac.endAt]; omega)
  · change z.value (z.index 28)+z.value (z.index 29)+(z.value (z.index 28)+z.value (z.index 29))=_
    rw [vu,vi,ve,left,right];rfl

#print axioms priceRun

end PortEpoch.Physical.Reader

