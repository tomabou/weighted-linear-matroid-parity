import PortEpochBirthLanes
import PortChartRecutEarly

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortChart.Exit (latch)
open PortEpoch.Physical.Recut (Appended Bundle Inputs aliasAfter placed ordinary)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
open PortGauge.Trim.Yard.Files.Repair.Rise (nextSlot history)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortSeat (Locked Locator)
variable {b:ParityUnits.Units f.desk.s.g Nat} {q:Nat} {routes:Nat→List Nat}

open PortEpoch.Physical.Recut (Earlier ordinaryPrefix)
open PortChart.Exit.SignedSweep (Flags)

theorem banners {bid:PortPivot.Bid} {L:Labels}
    (sp:PortFreshBank.Space t u z)
    (early:Earlier t u x y)
    (same:∀ i, header t≤i→i<extent t u→z.index i=y.index i)
    (h:PortBatchArchive.Banks t u bid L x) :
    PortBatchArchive.Banks t u bid L z :=by
  have b:=PortFreshBank.before t u
  have o:=PortScanArena.order t u
  have r:=sp.room
  refine ⟨h.tracked.move ?_ ?_,h.manifest.move ?_,by omega⟩
  · intro i l
    exact (same _ (by omega) (by omega)).trans (early _ (by omega) (by omega) (by omega))
  · intro i l
    exact (same _ (by omega) (by omega)).trans (early _ (by omega) (by omega) (by omega))
  intro i l e
  exact (same _ (by omega) (by omega)).trans (early _ (by omega) (by omega) (by omega))

theorem durable (g:Awake t sc u V x)
    (out:RecutAt g i j k x y s₁ s₂ xs p q) (early:Earlier t u x y)
    (app:Appended t u g.R y z s₂ g.r g.X.line g.d g.ds g.X.book
      (g.X.line.desk.indexedFork i j) k g.X.routes g.num g.past)
    (m:Drift t u g.R z v) :
    Flags t u g.bid g.X.line v ∧ PortFreshBank.Stored t u v xs ∧ v.result=x.result :=by
  have b:=app.ready.plan
  have u₀:=PortScanArena.order t u
  have pin:=b.arena.above
  have p:=banners b.space early (fun i h l=>app.lower i h (by omega)) g.flags
  have mask:=m.safe.mask b.arena
  obtain ⟨x₁,x₂,first,trail,_,cover⟩:=out.history
  exact ⟨m.flags b.arena p,
    (out.stock.keep app.pool).keep (fun _ lo hi=>mask.keep _ (by omega) hi (by omega)),
    m.safe.res.trans (app.res.trans (cover.frame.res.trans (trail.res.trans first.protected₀.res)))⟩

variable {g₀:Awake a₀.tab sc u V x}
theorem pressHeaders (legal:u.Legal) (wide:128≤header a₀.tab)
    (h:Secure g₀ E label pts l (k::xs)) (win:pair x=(i,j))
    (hit:g₀.X.line.desk.meet=some (i,j))
    (same:g₀.X.line.desk.ancestorAt i=g₀.X.line.desk.ancestorAt j) :
    ∃ y z s₁ s₂ p q,
      Runs sc u (press a₀) x z ((220*physical u.n+67)+routineFee a₀ u.n (donors g₀ i j) p q) ∧
      Frame a₀.tab u g₀.R x y ∧ pair y=(i,j) ∧ y.index (scratch u.n g₀.R)=2*k ∧
      RecutAt g₀ i j k y z s₁ s₂ xs p q ∧ Earlier a₀.tab u y z :=by
  obtain ⟨y,save,m,won,stored⟩:=beforePress h wide win
  have ready:=m.secure wide legal h
  obtain ⟨z,s₁,s₂,p,q,run,n,preserved⟩:=ordinaryPrefix a₀ (resume g₀ wide m)
    ready.toResources ready.deep hit same wide won
  exact ⟨y,z,s₁,s₂,p,q,save.seq run,m,won,stored,n,preserved⟩

#print axioms banners
#print axioms durable
#print axioms pressHeaders
end PortEpoch.Later.Selection
