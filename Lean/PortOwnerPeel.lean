import PortOwnerRedBook
/-! Locate and clear the one archived tag of the outgoing bud via the old canonical owner name, before opening any of the disclosed headers. -/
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

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

namespace Redirect

variable {job : Page P}

def lookup := block [.get 36 23,.inc 36,.inc 36,.inc 36,.get 36 36]
def seekTag := ((lookup ;;ₚ runUp 20 10 1 8) ;;ₚ runUp 37 20 36 1) ;;ₚ runUp 19 10 1 2
def clear := block [.save 37 16,.lit 18 0,.mov 21 14,.mov 22 13]
def launch := seekTag ;;ₚ clear

structure Pending (x y : Ctrl F P) (T N i : Nat) : Prop where
  name : y.index 36=i
  header : y.index 19=owner T N 0
  bank₀ : y.index 20=bank T N
  target : y.index 37=bank T N+i
  keep : ∀l,Page.stable l → y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem lookupRun (sc : Scalars P) (u : Input F P) (ptr : x.index 23=slot T D)
    (addr : x.index (slot T D)=owner T N k) (nm : x.index (owner T N k+3)=k) (lo : 49≤T) :
    ∃y,Runs sc u lookup x y 5 ∧ y.index 36=k ∧ (∀i,i≠36→y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result:=by
  let y:=after sc x [.get 36 23,.inc 36,.inc 36,.inc 36,.get 36 36]
  refine ⟨y,straight sc u x _,?_,?_,rfl,rfl,rfl⟩
  · have b : owner T N k+3≠36:=by unfold owner;omega
    simp [y,after,act,setI,put,ptr,addr,b,nm]
  intro i ne
  simp [y,after,act,setI,put,ne]

theorem seekTagRun (sc : Scalars P) (u : Input F P) (ptr : x.index 23=slot T D)
    (addr : x.index (slot T D)=owner T N k) (nm : x.index (owner T N k+3)=k) (lo : 49≤T)
    (small : k<N) (dim : x.index 1=N) (at₀ : x.index 10=T) :
    ∃y,Runs sc u seekTag x y (20*N+14) ∧ Pending x y T N k:=by
  obtain ⟨a,f,ak,ah,af,av,ar⟩:=lookupRun sc u ptr addr nm lo
  obtain ⟨b,g,b₀⟩:=runUpRun sc u a 20 10 1 8 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨c,h,c₀⟩:=runUpRun sc u b 37 20 36 1 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  obtain ⟨y,r,d₀⟩:=runUpRun sc u c 19 10 1 2 (by decide)
    (by unfold PortGauge.Trim.Yard.guard;decide) (by decide) (by decide)
  have bk : b.index 36=k:=(b₀.kept _ (by decide) (by decide)).trans ak
  have ck : c.index 36=k:=(c₀.kept _ (by decide) (by decide)).trans bk
  have hold (i : Nat) (hi : Page.stable i): c.index i=x.index i:=by
    unfold Page.stable at hi
    rw [c₀.kept _ (by omega) (by omega), b₀.kept _ (by omega) (by omega),ah _ (by omega)]
  have db : b.index 20=bank T N:=by
    rw [b₀.out,ah _ (by decide),ah _ (by decide),dim,at₀,bank,Nat.mul_comm _ 8]
  have dn : c.index 1=N:=(hold _ (by unfold Page.stable;decide)).trans dim
  have dt : c.index 10=T:=(hold _ (by unfold Page.stable;decide)).trans at₀
  rw [ah _ (by decide),dim] at g
  rw [bk] at h
  rw [dn] at r
  refine ⟨y,(((f.seq g).seq h).seq r).mono (by omega),
    (d₀.kept _ (by decide) (by decide)).trans ck,?_,?_,?_,?_,
    d₀.field.trans (c₀.field.trans (b₀.field.trans af)),d₀.val.trans (c₀.val.trans (b₀.val.trans av)),
    d₀.res.trans (c₀.res.trans (b₀.res.trans ar))⟩
  · rw [d₀.out,dn,dt,owner];omega
  · rw [d₀.kept _ (by decide) (by decide),c₀.kept _ (by decide) (by decide),db]
  · rw [d₀.kept _ (by decide) (by decide),c₀.out,bk,db,Nat.mul_one]
  intro i hi
  exact (d₀.kept _ hi.1 (by unfold Page.stable at hi;omega)).trans (hold _ hi)

structure Cleared (x y : Ctrl F P) (T N i : Nat) : Prop where
  off : y.index (bank T N+i)=0
  keep : ∀l,Page.stable l → l≠bank T N+i → y.index l=x.index l
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result

theorem clearRun (sc : Scalars P) (u : Input F P) (e : Pending x y job.T job.N k)
    (g : Fixed x job.T job.U job.M job.C job.H job.N) (lo : 49≤job.T) :
    ∃z,Runs sc u clear y z 4 ∧ Cleared x z job.T job.N k ∧ Page.Tabs job z 0 := by
  let L:=bank job.T job.N+k
  have low:49≤L:=by unfold L bank;omega
  have zero : y.index 16=0:=(e.keep _ (by unfold Page.stable;decide)).trans g.zero
  have left : y.index 14=job.C:=(e.keep _ (by unfold Page.stable;decide)).trans g.row
  have right : y.index 13=job.M:=(e.keep _ (by unfold Page.stable;decide)).trans g.mask
  let z:=after sc y [.save 37 16,.lit 18 0,.mov 21 14,.mov 22 13]
  have target : y.index 37=L:=e.target
  have stay (l : Nat) (hl : l≠18 ∧ l≠21 ∧ l≠22 ∧ l≠L) : z.index l=y.index l:=by
    simp [z,after,act,setI,put,target,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2]
  refine ⟨z,straight sc u y _,⟨?_,?_,e.field,e.val,e.res⟩,?_,?_,?_,?_,?_⟩
  · change z.index L=0
    simp [z,after,act,setI,put,target,zero,show L≠18 by omega,show L≠21 by omega,show L≠22 by omega]
  · intro l hl ne
    change l≠L at ne
    exact (stay l (by unfold Page.stable at hl;omega)).trans (e.keep l hl)
  · simp [z,after,act,setI,put]
  · exact (stay _ (by omega)).trans e.header
  · simpa only [Nat.add_zero] using (stay 20 (by omega)).trans e.bank₀
  · simp [z,after,act,setI,put,target,left,show 14≠L by omega]
  simp [z,after,act,setI,put,target,right,show 13≠L by omega]

#print axioms seekTagRun
#print axioms clearRun

end Redirect

end Arm

end PortOwnerView

