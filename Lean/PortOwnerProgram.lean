import PortOwnerLocate
import PortOwnerFrame
/-! Construction of the physical row-address table and the empty crown tape. Control writes are limited to two reserved words and a contiguous pair of linear rows. -/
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

def stable (R V N i : Nat) :=
  (i<10 ∨ 48<i) ∧ (i<index R N ∨ index R N+2≤i) ∧
    (i<atlas V N ∨ atlas V N+2*N≤i)

structure Span (x y : Ctrl F P) (R V N : Nat) : Prop where
  keep : ∀i,stable R V N i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

structure Ahead (y : Ctrl F P) (R V N : Nat) : Prop where
  dim : y.index 1=N
  square : y.index (index R N)=atlas V N
  door : y.index (index R N+1)=V+8*(N*N)
  row : y.index 30=layer V N 0
  address : y.index 31=atlas V N
  top : y.index 37=crowns V N
  count : y.index 34=0
  blank : y.index 35=0

def pin := block [.save 35 31,.inc 35,.save 35 32,.lit 34 0,.lit 35 0] ;;ₚ runUp 37 31 1 1

theorem pinRun (sc : Scalars P) (u : Input F P)
    (b : Begin x R N V) (a : Here x y N V N)
    (lo : 49≤index R N) :
    ∃z,Runs sc u pin y z (4*N+8) ∧ Span x z R V N ∧ Ahead z R V N := by
  let r:=index R N
  have base : y.index 35=r :=(a.keep _ (by unfold fixed;decide)).trans b.ptr
  have inner : y.index 1=N :=(a.keep _ (by unfold fixed;decide)).trans b.dim
  let m:=setI (setI (setI (setI (setI y r (y.index 31)) 35 (r+1))
    (r+1) (y.index 32)) 34 0) 35 0
  have run : Runs sc u (block [.save 35 31,.inc 35,.save 35 32,.lit 34 0,.lit 35 0]) y m 5 := by
    have eq : after sc y [.save 35 31,.inc 35,.save 35 32,.lit 34 0,.lit 35 0]=m := by
      simp [after,act,setI,put,m,base,show 35≠r by unfold r;omega,show 32≠r by unfold r;omega]
    rw [←eq];exact straight sc u y _
  have rr : 49≤r:=lo
  have same (i : Nat) (h : i≠35 ∧ i≠34 ∧ i≠r ∧ i≠r+1) : m.index i=y.index i := by
    unfold m
    repeat rw [set_ne _ _ (by omega)]
  have L : m.index r=atlas V N := by
    unfold m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    exact a.mid
  have H : m.index (r+1)=V+8*(N*N) := by
    unfold m
    rw [set_ne _ _ (by omega),set_ne _ _ (by omega),set_eq]
    exact a.last
  obtain ⟨z,c,e⟩:=runUpRun sc u m 37 31 1 1 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;omega) (by decide) (by decide)
  rw [same 1 (by omega),inner] at c e
  refine ⟨z,(run.seq c).mono (by omega),⟨?_,e.field.trans a.field,e.val.trans a.val,e.res.trans a.res⟩,
    ⟨(e.kept _ (by decide) (by decide)).trans ((same _ (by omega)).trans inner),?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i h
    unfold stable at h
    unfold r at *
    rw [e.kept _ (by omega) (by omega),same _ (by omega),a.keep _ (by unfold fixed;omega)]
  · exact (e.kept _ (by omega) (by omega)).trans L
  · exact (e.kept _ (by omega) (by omega)).trans H
  · rw [e.kept _ (by decide) (by decide),same _ (by omega),a.left]
    simp [layer]
  · rw [e.kept _ (by decide) (by decide),same _ (by omega)]
    exact a.mid
  · rw [e.out,same _ (by omega),a.mid,crowns,atlas,Nat.mul_one]
  · rw [e.kept _ (by decide) (by decide)]
    unfold m
    rw [set_ne _ _ (by decide),set_eq]
  rw [e.kept _ (by decide) (by decide)]
  exact set_eq _ _ _

#print axioms pinRun
end Machine

end PortOwnerView

