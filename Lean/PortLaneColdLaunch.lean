import PortLaneColdFloor

/-! Cold physical scene through resident-bank construction, pair seeding,
padding, sentinel isolation and dynamic pointer placement. This endpoint
does not silently assume that the manager has trimmed or advanced a lane. -/
namespace PortLaneColdLaunch
open PortCold (Prepared)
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


open PortRecordStart (Reload output)
open PortScanRecovered (View Ready beforeScan)
open PortScanArena (Frame Arena Protected order below)
open PortRecordBank (Trees)
open PortSeedPair (Padded)

open PortSeedPair (plant pad padAll)
open PortScanArena (dynamic)
open PortSeedStage (threshold)

def cmd (t : Table) := PortCold.cmd t ;;ₚ PortLaneColdFloor.program t

abbrev Init (L : Nat) (prior : PortRosterBootPC.Ready t price D x) (y : Ctrl F P) (trees : Trees) :=
  Prepared prior y trees ∧ y.index 87=PortScanArena.limit D.u.n (x.index 2)-D.N ∧
  y.index 60+L*(8*PortScanSort.levels D.N+4*PortScanSort.levels D.N)+
    (D.N*D.N)*(4*PortScanSort.levels D.N)+4*PortScanSort.levels D.N≤y.index 87 ∧
  y.index 87+2*PortScanSort.levels D.N≤PortScanArena.limit D.u.n (x.index 2)

theorem run (h : PortScanBoot.Ready a price D z) (wide : 128≤header a.tab) :
    ∃ (x y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D x) (trees : Trees),
      Runs D.sc D.u (cmd a.tab) z y (32*D.N*packet a.tab D.u.n) ∧
      Init (2*D.N) prior y trees := by
  obtain ⟨x,u,prior,trees,a₀,h₀,keep⟩ := PortCold.banksReady h wide
  obtain ⟨v,a₁,h₁,protectedBand⟩ := padAll h₀ wide keep
  have dim : v.index 1=physical D.u.n := h₁.chart.first.resident.buffer.live.factors.dim
  obtain ⟨m,a₂,loc,g,val,mem,res⟩ := PortSeedCursor.stride D.sc (u:=D.u) dim h₁.heap.high
  have warmed : Prepared prior m trees :=
    ⟨h₁.paddedNext wide (fun i h=>g i (by omega) (by omega))
        (g 70 (by decide) (by decide)) (g 80 (by decide) (by decide))
        (g 82 (by decide) (by decide)) val mem res,
      fun i l r=>(g i (by omega) (by omega)).trans (protectedBand i l r),loc⟩
  obtain ⟨y,last,p,v₀,v₁,v₂,_⟩ := PortLaneColdFloor.initialise warmed wide (Nat.le_refl (2*D.N))
  refine ⟨x,y,prior,trees,?_,p,v₀,v₁,v₂⟩
  unfold cmd PortCold.cmd
  apply ((a₀.seq (a₁.seq a₂)).seq last).mono
  have low := Nat.mul_le_mul_left D.N (show 68≤packet a.tab D.u.n by unfold packet;omega)
  have n : 64≤D.N := by have := D.positive;unfold Job.N;omega
  change 16*D.N*packet a.tab D.u.n+28+(123*D.N+(491*D.N+5))+
    (PortScanMeta.fee D.N+4*D.N+40)≤_
  unfold PortScanMeta.fee
  rw [Nat.mul_assoc 16,Nat.mul_assoc 32]
  omega

def before (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) := entry a.tab price ++ pre a price
def insert (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  (cmd a.tab).emit (addr (before a price))
def middle (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (rest : Program) :=
  PortScanBoot.middle a price (insert a price ++ rest)
def cursor (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  addr (before a price)+(cmd a.tab).size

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
      Init (2*D.N) prior y trees := by
  obtain ⟨z,i,r,lim,b⟩ := PortScanBoot.enter a reject ret (insert a price ++ rest) gap tail ht h
  obtain ⟨w,y,prior,trees,p,q⟩ := run b wide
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
    Nat.le_trans (by rw [Nat.add_comm];exact Nat.add_le_add lim l) (PortSeedStage.paid a D.positive hc deg),q⟩


#print axioms run
#print axioms enter
end PortLaneColdLaunch
