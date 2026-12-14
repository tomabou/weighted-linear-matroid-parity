import PortOwnerEdit
/-! Receipt of a cap price-slot address performs all mask, orientation and disclosure address arithmetic on tape. -/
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

variable {U o : Nat}
open PortGauge.Trim.Yard.Files (Saved)
open PortChart.Exit.Reopen (bud)

structure Same (x y : Ctrl F P) : Prop where
  keep : ∀i,core i→y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem Same.trans (p : Same x y) (q : Same y z) : Same x z :=
  ⟨fun _ i=>(q.keep _ i).trans (p.keep _ i),q.field.trans p.field,q.val.trans p.val,q.res.trans p.res⟩

def getCard := block [.get 20 27,.mov 28 27,.inc 28,.get 21 28,.inc 28,.inc 28,.get 32 28]
def point := (runUp 30 26 20 1 ;;ₚ runUp 31 26 1 1) ;;ₚ runUp 28 32 20 1

structure Card (x : Ctrl F P) (w : Books P) (k M : Nat) : Prop where
  left : x.index 20=(w.link k).1
  right : x.index 21=(w.link k).2
  mask : x.index 32=M

structure AtRow (y : Ctrl F P) (w : Books P) (k V N M : Nat) : Prop extends Card y w k M where
  row : y.index 30=atlas V N+(w.link k).1
  top : y.index 31=crowns V N
  bit : y.index 28=M+(w.link k).1

theorem getCardRun (sc : Scalars P) (u : Input F P) (low : 49≤S)
    (p : Saved x N S M T U w k o) (address : x.index 27=S) :
    ∃y,Runs sc u getCard x y 7 ∧ Same x y ∧ Card y w k M := by
  let y:=setI (setI (setI (setI (setI (setI (setI x 20 (w.link k).1) 28 S) 28 (S+1))
    21 (w.link k).2) 28 (S+2)) 28 (S+3)) 32 M
  have c : Runs sc u getCard x y 7 := by
    have e : after sc x [.get 20 27,.mov 28 27,.inc 28,.get 21 28,.inc 28,.inc 28,.get 32 28]=y := by
      simp [after,act,setI,put,y,address,p.first,p.second,p.mask,
        show S+1≠20 by omega,show S+1≠28 by omega,show S+3≠20 by omega,
        show S+3≠21 by omega,show S+3≠28 by omega]
    rw [←e]
    exact straight sc u x _
  refine ⟨y,c,⟨?_,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  intro i h
  unfold core at h
  unfold y
  repeat rw [set_ne _ _ (by omega)]

theorem pointRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=N)
    (at₀ : x.index 26=atlas V N) (a : Card x w k M) (hi : (w.link k).1<N) :
    ∃y,Runs sc u point x y (12*N+9) ∧ Same x y ∧ AtRow y w k V N M := by
  obtain ⟨v,p,r⟩:=runUpRun sc u x 30 26 20 1 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  obtain ⟨z,q,b⟩:=runUpRun sc u v 31 26 1 1 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  obtain ⟨y,t,c⟩:=runUpRun sc u z 28 32 20 1 (by decide) (by unfold PortGauge.Trim.Yard.guard;decide)
    (by decide) (by decide)
  have hold (i : Nat) (h : i≠11 ∧ i≠28 ∧ i≠30 ∧ i≠31) : y.index i=x.index i :=
    (c.kept _ h.1 (by omega)).trans ((b.kept _ h.1 (by omega)).trans (r.kept _ h.1 (by omega)))
  have saved (i : Nat) (h : i≠11 ∧ i≠30 ∧ i≠31) : z.index i=x.index i :=
    (b.kept _ h.1 (by omega)).trans (r.kept _ h.1 (by omega))
  rw [a.left] at p
  rw [r.kept _ (by decide) (by decide),dim] at q
  rw [saved _ (by decide),a.left] at t
  refine ⟨y,((p.seq q).seq t).mono (by omega),
    ⟨fun _ e=>hold _ (by unfold core at e;omega),c.field.trans (b.field.trans r.field),
      c.val.trans (b.val.trans r.val),c.res.trans (b.res.trans r.res)⟩,
    ⟨(hold _ (by decide)).trans a.left,(hold _ (by decide)).trans a.right,
      (hold _ (by decide)).trans a.mask⟩,?_,?_,?_⟩
  · rw [c.kept _ (by decide) (by decide),b.kept _ (by decide) (by decide),r.out,at₀,a.left,Nat.mul_one]
  · rw [c.kept _ (by decide) (by decide),b.out,r.kept _ (by decide) (by decide),
      r.kept _ (by decide) (by decide),at₀,dim,Nat.mul_one,crowns]
  rw [c.out,saved _ (by decide),saved _ (by decide),a.mask,a.left,Nat.mul_one]

#print axioms pointRun
end Machine

end PortOwnerView

