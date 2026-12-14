import PortOwnerProgram
/-! A loop of exactly N unary row-pointer additions populates the address table, simultaneously setting the top marker tape to the empty marker. -/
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

def issue := block [.save 31 30,.save 37 35,.inc 31,.inc 37,.inc 34] ;;ₚ hop 30 1 1
def write := loop (.le 1 34) issue
structure Scroll (x y : Ctrl F P) (R V N j : Nat) : Prop extends Span x y R V N where
  dim : y.index 1=N
  square : y.index (index R N)=atlas V N
  door : y.index (index R N+1)=V+8*(N*N)
  row : y.index 30=layer V N j
  address : y.index 31=atlas V N+j
  top : y.index 37=crowns V N+j
  count : y.index 34=j
  blank : y.index 35=0
  slot : ∀i<j,y.index (atlas V N+i)=layer V N i
  code : ∀i<j,y.index (crowns V N+i)=0

theorem Scroll.advance (sc : Scalars P) (u : Input F P) (b : Scroll x y R V N j)
    (lo : 49≤index R N) (hi : index R N+2≤atlas V N) (lt : j<N) :
    ∃z,Runs sc u issue y z (4*N+7) ∧ Scroll x z R V N (j+1) := by
  let A:=atlas V N+j
  let B:=crowns V N+j
  have L : 49≤A := by unfold A;omega
  have H : A<B := by unfold A B crowns;omega
  let m:=setI (setI (setI (setI (setI y A (y.index 30)) B (y.index 35)) 31 (A+1)) 37 (B+1)) 34 (j+1)
  have c : Runs sc u (block [.save 31 30,.save 37 35,.inc 31,.inc 37,.inc 34]) y m 5 := by
    have aa : y.index 31=A:=b.address
    have bb : y.index 37=B:=b.top
    have eq : after sc y [.save 31 30,.save 37 35,.inc 31,.inc 37,.inc 34]=m := by
      simp [after,act,setI,put,m,aa,bb,b.count,show 37≠A by omega,show 35≠A by omega,
        show 31≠A by omega,show 31≠B by omega,show 37≠B by omega,
        show 34≠A by omega,show 34≠B by omega]
    rw [←eq];exact straight sc u y _
  have save (i : Nat) (q : i≠A ∧ i≠B ∧ i≠31 ∧ i≠37 ∧ i≠34) : m.index i=y.index i := by
    unfold m
    repeat rw [set_ne _ _ (by omega)]
  have d:=hopRun sc u m 30 1 1 (by decide) (by decide) (by decide)
  rw [save 1 (by omega),b.dim] at d
  let z:=jumped m 30 1 N
  have back (i : Nat) (q : i≠11 ∧ i≠30) : z.index i=m.index i := by
    unfold z jumped
    rw [set_ne _ _ q.1,set_ne _ _ q.2]
  have held (i : Nat) (q : i≠11 ∧ i≠30 ∧ i≠A ∧ i≠B ∧ i≠31 ∧ i≠37 ∧ i≠34) :
      z.index i=y.index i := (back _ ⟨q.1,q.2.1⟩).trans (save _ q.2.2)
  have above : index R N+2≤A:=by unfold A;omega
  refine ⟨z,(c.seq d).mono (by omega),⟨?_,b.field,b.val,b.res⟩,
    (held _ (by omega)).trans b.dim,(held _ (by omega)).trans b.square,
    (held _ (by omega)).trans b.door,?_,?_,?_,?_,(held _ (by omega)).trans b.blank,?_,?_⟩
  · intro i hi
    apply Eq.trans _ (b.keep _ hi)
    apply held
    unfold stable at hi
    unfold A B crowns
    omega
  · unfold z jumped
    rw [set_ne _ _ (by decide),set_eq,save _ (by omega),b.row,Nat.mul_one]
    unfold layer;rw [Nat.mul_succ,Nat.add_assoc]
  · rw [back _ (by decide)]
    unfold m
    rw [set_ne _ _ (by decide),set_ne _ _ (by decide),set_eq]
    exact Nat.add_assoc _ _ _
  · rw [back _ (by decide)]
    unfold m
    rw [set_ne _ _ (by decide),set_eq]
    exact Nat.add_assoc _ _ _
  · rw [back _ (by decide)]
    exact set_eq _ _ _
  · intro i m₀
    by_cases v : i=j
    · subst i
      change z.index A=_
      rw [back _ (by omega)]
      unfold m
      rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),
        set_ne _ _ (by omega),set_eq,b.row]
    rw [held _ (by unfold A B crowns;omega),b.slot _ (by omega)]
  intro i m₀
  by_cases v : i=j
  · subst i
    change z.index B=_
    rw [back _ (by omega)]
    unfold m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq,b.blank]
  rw [held _ (by unfold A B crowns;omega),b.code _ (by omega)]

theorem writeRun (sc : Scalars P) (u : Input F P) (g : Span x y R V N) (b : Ahead y R V N)
    (lo : 49≤index R N) (hi : index R N+2≤atlas V N) :
    ∃z,Runs sc u write y z (N*(4*N+7+2)+1) ∧ Scroll x z R V N N := by
  refine iterate (fun j z=>Scroll x z R V N j) ?_ ?_ ?_
  · exact ⟨g,b.dim,b.square,b.door,b.row,b.address,b.top,b.count,b.blank,
      fun i m=>False.elim (by omega),fun i m=>False.elim (by omega)⟩
  · intro i lt z a
    exact ⟨by rw [test,a.dim,a.count];omega,a.advance sc u lo hi lt⟩
  intro z a
  rw [test,a.dim,a.count];exact Nat.le_refl _

#print axioms writeRun
end Machine

end PortOwnerView

