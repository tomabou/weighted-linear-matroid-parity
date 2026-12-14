import PortOwnerCell
/-! The initialized release cursor realizes one in-bounds cell edit with a 13-instruction budget and explicit frame. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Machine

def outside (C T n i : Nat) :=
  (i<30 ∨ 39<i ∨ 34≤i ∧ i≤36) ∧ (i<C ∨ C+n≤i) ∧ (i<T ∨ T+n≤i)

structure Beat (x y : Ctrl F P) (add : Bool) (M C T j b : Nat) : Prop where
  row : y.index C=nextRow add (x.index M) (x.index C) (x.index T)
  cap : y.index T=nextCrown add (x.index M) (x.index C) (x.index T) j b
  keep : ∀i,outside C T 1 i→y.index i=x.index i
  c : y.index 30=C+1
  t : y.index 31=T+1
  m : y.index 32=M+1
  j₁ : y.index 33=j+1
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem beatRun (sc : Scalars P) (u : Input F P) (add : Bool) (c : x.index 30=C)
    (t : x.index 31=T) (m : x.index 32=M) (cnt : x.index 33=j) (b : x.index 34=B)
    (z : x.index 35=0) (low : 49≤M) (high : M<C) (tall : C<T) :
    ∃y,Runs sc u (localStep add) x y 13 ∧ Beat x y add M C T j B := by
  let w:=setI (setI (setI x 37 (x.index M)) 38 (x.index T)) 39 (x.index C)
  have a : Runs sc u (block [.get 37 32,.get 38 31,.get 39 30]) x w 3 := by
    have e : after sc x [.get 37 32,.get 38 31,.get 39 30]=w := by
      simp [after,act,setI,put,w,c,t,m,show C≠37 by omega,show T≠37 by omega,show C≠38 by omega]
    rw [←e]; exact straight sc u x _
  have hold (i : Nat) (s : i<37 ∨ 39<i) : w.index i=x.index i := by
    unfold w
    repeat rw [set_ne _ _ (by omega)]
  have h:=chooseRun sc u (x:=w) add
    (by rw [hold _ (by decide),c];omega) ((hold _ (by decide)).trans z)
  have bit : w.index 37=x.index M:=by unfold w;rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
  have now : w.index 38=x.index T:=by unfold w;rw [set_ne _ _ (by decide),set_eq]
  have old : w.index 39=x.index C:=set_eq _ _ _
  rw [hold 30 (by decide),hold 31 (by decide),hold 33 (by decide),hold 34 (by decide),
    c,t,cnt,b,bit,now,old] at h
  let k:=setPair w C T (nextRow add (x.index M) (x.index C) (x.index T))
    (nextCrown add (x.index M) (x.index C) (x.index T) j B)
  have pre (i : Nat) (s : i<37 ∨ 39<i) (l : i≠C) (r : i≠T) : k.index i=x.index i := by
    unfold k setPair
    rw [set_ne _ _ r,set_ne _ _ l,hold _ s]
  let y:=setI (setI (setI (setI k 30 (C+1)) 31 (T+1)) 32 (M+1)) 33 (j+1)
  have p : Runs sc u (block [.inc 30,.inc 31,.inc 32,.inc 33]) k y 4 := by
    have e : after sc k [.inc 30,.inc 31,.inc 32,.inc 33]=y := by
      simp [after,act,setI,put,y,pre 30 (by decide) (by omega) (by omega),
        pre 31 (by decide) (by omega) (by omega),pre 32 (by decide) (by omega) (by omega),
        pre 33 (by decide) (by omega) (by omega),c,t,m,cnt]
    rw [←e]; exact straight sc u k _
  have tail (i : Nat) (s : i<30 ∨ 33<i) : y.index i=k.index i := by
    unfold y
    repeat rw [set_ne _ _ (by omega)]
  refine ⟨y,(a.seq h).seq p,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · rw [tail _ (by omega)]
    unfold k setPair
    rw [set_ne _ _ (by omega),set_eq]
  · rw [tail _ (by omega)]
    exact set_eq _ _ _
  · intro i ok
    unfold outside at ok
    exact (tail _ (by omega)).trans (pre _ (by omega) (by omega) (by omega))
  all_goals simp [y,setI,put]

#print axioms beatRun
end Machine

end PortOwnerView

