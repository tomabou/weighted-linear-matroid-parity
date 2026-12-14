import PortScanGuard
import PortRosterBootPC

/-!
The prefix includes the actual signed startup, first physical record
bank and a one-time frontier relocation. We pay the latter separately
out of a spare phase, not out of an artificial contact or rebuild.
-/
namespace PortScanBoot
open Lean.Grind ParityCode ParityRectRun
open PortChart hiding physical
open PortTracked
open PortController (step join)
open PortPivot (phase2)
open TensorBlocks (Table)
open RollKernel (Recipe)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortResidual (period)
open FiveBound (width)
open StencilRelink (Buffer)

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest gap tail : Program}
  {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {D : Job F P} {x y z : Ctrl F P} {t : Table} {u : Input F P}


open PortRosterBootPC (before codeAt cursor launch)
open PortScanArena (Arena Frame)

def amount (a : Recipe .rect (2*k) (4*k+1)) (n : Nat) :=
  18582*n+PortScanArena.fee a n

theorem paid (a : Recipe .rect (2*k) (4*k+1)) {n : Nat} (hn : 0<n)
    (hc : 320≤c) (deg : Nat) : amount a n≤period a c deg n := by
  have h : 0<physical n := by unfold physical;omega
  have low : 18582*n≤300*physical n := by unfold physical;omega
  have w := FiveBound.width_pos hn
  have p := Nat.le_mul_of_pos_right (physical n) h
  have v := Nat.le_mul_of_pos_right (physical n*physical n) w
  have z := PortScanArena.charged a hn
  let R := PortDispatchLedger.kernel a n
  have rate : 320≤PortAdaptive.factor (PortDispatchSteps.total a c) deg n :=
    Nat.le_trans (by unfold PortDispatchSteps.total;omega)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have units : (physical n)^2+R ≤ PortBill.resetLimit n*((physical n)^2+R) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold amount period PortResidual.tariff
  rw [PortFuel.scale]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ rate)
  change _≤320*PortBill.cost _ (PortBill.rent _ R)
  have g : StencilBufferIO.fee a (physical n)=R+1+256*(physical n)^2 := rfl
  rw [g] at z
  simp only [PortBill.cost,PortBill.ceiling,PortBill.rent,PhaseMachine.Bill.price,
    Nat.mul_assoc 60,Nat.pow_two] at units z ⊢
  omega

def entry (t : Table) (price : Cmd) := before t price ++ codeAt t price
def pre (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  (PortScanArena.cmd a).emit (addr (entry a.tab price))
def middle (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (rest : Program) :=
  PortRosterBootPC.middle a.tab price (pre a price ++ rest)
def resume (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  addr (entry a.tab price) + (PortScanArena.cmd a).size

theorem origin (t : Table) (price : Cmd) :
    addr (entry t price)=cursor t price := by
  unfold entry cursor addr codeAt
  rw [List.length_append,Cmd.length,Nat.add_assoc]

structure Ready (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (D : Job F P) (z : Ctrl F P) : Prop where
  prior : ∃ x, PortRosterBootPC.Ready a.tab price D x ∧ Frame a.tab D.u x z ∧
    Arena a.tab D.u (x.index 2) z ∧ z.index (PortFreshBank.top a.tab D.u+2)=x.index 2
  buffer : Buffer a.tab (FiveStore.initial (phase2 D.u D.d).M) (physical D.u.n)
    (width D.u.n) (directory a.tab D.u.n) (tape z)
  pc : z.pc=resume a price

theorem enter (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (ht : D.header=header a.tab) (h : Start a.tab price D x) :
    ∃ z i, Segment (step (body a price reject ret (middle a price rest) gap tail)
        D.sc D.u) x z i ∧ i ≤ amount a D.u.n ∧ Ready a price D z := by
  obtain ⟨w,i,r,b,q⟩ := launch a reject ret (pre a price ++ rest) gap tail ht h
  have pad : PortFreshBank.top a.tab D.u+8≤w.index (header a.tab+1) := by
    rw [q.toSorted.fresh.base]
    have := PortFreshBank.job D ht
    omega
  obtain ⟨y,p,e,g,f,o⟩ := PortScanArena.initial a D.sc q.opened.loaded.space pad q.opened.chart.buffer
  obtain ⟨suf,pos⟩ := PortRosterBootPC.placed a price reject ret (pre a price ++ rest) gap tail
  let s := entry a.tab price
  have pc : w.pc=addr s := q.pc.trans (origin a.tab price).symm
  have len : (PortController.program s).length=addr s := by rw [progEq,List.length_append];rfl
  obtain ⟨j,l,c⟩ := p (PortController.program s) (rest++suf)
  rw [len,show jump w (addr s)=w from by rw [←pc];rfl] at c
  have seg : Segment (step (body a price reject ret (middle a price rest) gap tail)
      D.sc D.u) w (jump y (resume a price)) j := by
    rw [step,middle,pos]
    rw [progEq]
    rw [progEq s] at c
    simp only [pre,s,entry,List.append_assoc] at c ⊢
    exact c
  refine ⟨_,_,join r seg,?_,⟨⟨w,q,⟨f.alloc,f.keep,f.field,f.val,f.res⟩,⟨g.above,g.safe,g.first,g.last⟩,o⟩,e,rfl⟩⟩
  unfold amount
  omega

#print axioms paid
#print axioms enter
end PortScanBoot

