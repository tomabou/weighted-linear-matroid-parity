import PortAtlasPC
/-! Unconditional physical ordinary phase prefix from the actual public instruction. -/
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)


theorem first (a : Recipe .rect (2*k) (4*k+1))
    (reject ret same cross : Nat) (right gap tail : Program)
    (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortSeedStage.threshold a.tab≤c) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w) (b : Cycle F P) (n : Nat),
      Segment (step (body a price reject ret (middle a price
        (prefixCode a price same cross right)) gap tail) D.sc D.u) x y n ∧
      n≤period a c deg D.u.n+(fee prior 16 + (charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2)) ∧ ∃ l r, Reached prior b y l r same cross := by
  obtain ⟨w,z,prior,trees,i,walk,b,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (prefixCode a price same cross right) gap tail ht wide hc deg st
  have init := PortZeroPC.relocate (PortZeroPC.jumped z (cursor a price)) initial wide
  obtain ⟨y,b₁,l₁,r₁,n,r,s,q⟩ := run a init wide reject ret same cross right gap tail rfl
  exact ⟨w,y,prior,b₁,n+i,join walk r,by omega,l₁,r₁,q⟩

theorem raw (a : Recipe .rect (2*k) (4*k+1)) (reject ret same cross : Nat)
    (right gap tail : Program) (wide : 128≤header a.tab)
    (hc : PortSeedStage.threshold a.tab≤c) (deg : Nat)
    (pass : UniformPrice price C) (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ (D : Job F P) (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w)
      (b : Cycle F P) (pre n : Nat), D.u=u ∧ D.sc=sc ∧ pre≤(C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      n≤period a c deg u.n+(fee prior 16 + (charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2)) ∧
      Segment (step (body a price reject ret (middle a price
        (prefixCode a price same cross right)) gap tail) sc u) u.start y (n+pre) ∧
      ∃ l r, Reached prior b y l r same cross := by
  let code := middle a price (prefixCode a price same cross right)
  obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret code gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : PortTracked.Start a.tab price D y := start rfl pc b
  obtain ⟨w,v,prior,b₁,j,firstSeg,pay,selected⟩ :=
    first a reject ret same cross right gap tail rfl wide hc deg st
  exact ⟨D,w,v,prior,b₁,i,j,rfl,rfl,lim,pay,join p firstSeg,selected⟩

#print axioms first
#print axioms raw
end PortAtlasPC

