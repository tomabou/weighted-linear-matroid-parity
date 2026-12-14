import PortScanHost
import PortScanBanks

/-! Exact placement and startup debit for the program extended by
the first four-class matrix of search indexes. The log remains blank:
all search calls, including the first, retain their full tariff. -/
namespace PortScanStage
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

open PortPrefix (Certified)
open PortResidual (monotone tariff)
open PortLaunch (initialLog)
open PortChart.PriceBank (program)
variable {sc : Scalars P} {C : Nat}


open PortScanRecovered (banks)
open PortScanTariff (unit packet)
open PortScanBoot (entry pre amount)

def threshold (t : Table) := 320+unit t

theorem paid (a : Recipe .rect (2*k) (4*k+1)) {n : Nat} (hn : 0<n)
    (hc : threshold a.tab≤c) (deg : Nat) :
    amount a n + 16*physical n*packet a.tab n ≤ period a c deg n := by
  have prepay := PortScanBoot.paid a hn (Nat.le_refl 320) deg
  have rate : PortAdaptive.factor (PortDispatchSteps.total a 320) deg n+unit a.tab ≤
      PortAdaptive.factor (PortDispatchSteps.total a c) deg n := by
    have grow : PortDispatchSteps.total a 320+unit a.tab≤PortDispatchSteps.total a c := by
      unfold PortDispatchSteps.total
      unfold threshold at hc
      omega
    have p := Nat.mul_le_mul_right ((n.log2+1)^deg) grow
    rw [Nat.add_mul] at p
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _)
      (Nat.le_mul_of_pos_right (unit a.tab) (Nat.pow_pos (Nat.succ_pos n.log2)))) p
  unfold period PortResidual.tariff at prepay ⊢
  rw [PortFuel.scale] at prepay ⊢
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ rate)
  rw [Nat.add_mul]
  apply Nat.add_le_add prepay
  have p := Nat.mul_le_mul_left (16*physical n) (PortScanTariff.bound a.tab hn)
  rw [Nat.mul_left_comm] at p
  refine Nat.le_trans p (Nat.mul_le_mul_left _ ?_)
  have natural : physical n≤(physical n)^2 := by
    rw [Nat.pow_two];exact Nat.le_mul_of_pos_right _ (by unfold physical;omega)
  have tight := Nat.mul_le_mul_right (width n)
    (show 16*physical n≤60*(physical n)^2 by omega)
  simp only [PortBill.cost,PortBill.ceiling,PortBill.rent,PhaseMachine.Bill.price]
  omega

def before (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) := entry a.tab price ++ pre a price
def insert (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  (banks a.tab).emit (addr (before a price))
def middle (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (rest : Program) :=
  PortScanBoot.middle a price (insert a price ++ rest)
def cursor (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  addr (before a price)+(banks a.tab).size

theorem pc (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :
    addr (before a price)=PortScanBoot.resume a price := by
  unfold before PortScanBoot.resume pre addr
  rw [List.length_append,Cmd.length,Nat.add_assoc]

theorem placed (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd)
    (reject ret : Nat) (rest gap tail : Program) : ∃ suffix,
    body a price reject ret (middle a price rest) gap tail =
      before a price ++ insert a price ++ rest ++ suffix := by
  obtain ⟨suf,pos⟩ := PortRosterBootPC.placed a price reject ret
    (pre a price ++ (insert a price ++ rest)) gap tail
  refine ⟨suf,?_⟩
  rw [middle,PortScanBoot.middle,pos]
  simp only [before,PortScanBoot.entry,List.append_assoc]

theorem enter (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest gap tail : Program) (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : threshold a.tab≤c) (deg : Nat) (h : Start a.tab price D x) :
    ∃ (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w)
      (trees : PortRecordBank.Trees) (i : Nat),
      Segment (step (body a price reject ret (middle a price rest) gap tail)
        D.sc D.u) x (jump y (cursor a price)) i ∧ i ≤ period a c deg D.u.n ∧
      PortScanRecovered.Ready prior y trees := by
  obtain ⟨z,i,r,lim,b⟩ := PortScanBoot.enter a reject ret (insert a price ++ rest) gap tail ht h
  obtain ⟨w,y,prior,trees,p,q⟩ := PortScanRecovered.run b wide
  obtain ⟨suf,pos⟩ := placed a price reject ret rest gap tail
  let s := before a price
  have eq : z.pc=addr s := b.pc.trans (pc a price).symm
  have len : (PortController.program s).length=addr s := by rw [progEq,List.length_append];rfl
  obtain ⟨j,l,f⟩ := p (PortController.program s) (rest++suf)
  rw [len,show jump z (addr s)=z from by rw [←eq];rfl] at f
  have seg : Segment (step (body a price reject ret (middle a price rest) gap tail)
      D.sc D.u) z (jump y (cursor a price)) j := by
    rw [step,pos,progEq]
    rw [progEq s] at f
    simp only [insert,s,List.append_assoc] at f ⊢
    exact f
  exact ⟨w,y,prior,trees,_,join r seg,
    Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add lim l) (paid a D.positive hc deg),q⟩

#print axioms paid
#print axioms enter
end PortScanStage

