import PortEpochSelectDispatch
import PortOwnerFrame
/-! The dispatcher preserves both the historical alias ledger and the
resident ancestry cache used by the eventual release. -/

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

abbrev Index (g:Awake t sc u V x) :=
  Cached x (physical u.n) g.R (vault u.n g.R) g.X.book

structure Owned (g:Awake t sc u V x) (E:Record) (label:Nat→Nat) (pts:List (Sample F P))
    (l:Log F P) (xs:List Nat) : Prop extends Resources g E label pts l xs where
  cache : Index g

theorem fencePin (pos : 0<n) (h : Fence (physical n) R (vault n R) i) :
    R+298*physical n≤i ∧ i<PortScanArena.limit n R ∧
    (i<queue (physical n) R ∨ R+512*physical n≤i) := by
  have near:=PortGauge.Trim.Yard.facts pos
  have lim:=PortGauge.Trim.Yard.fence R pos
  unfold PortGauge.Trim.Yard.endBox PortGauge.Trim.Yard.roof at lim
  rw [PortGauge.Trim.Yard.pulseEq] at lim
  have lo:64≤physical n:=by unfold physical;omega
  unfold PortOwnerView.Fence PortOwnerView.index vault at h
  unfold queue;omega

theorem copied (old:Index g)
    (same:∀i,g.R+298*physical u.n≤i→i<PortScanArena.limit u.n g.R→y.index i=x.index i) :
    Cached y (physical u.n) g.R (vault u.n g.R) g.X.book :=
  Cached.keep (by have :=g.file.bank.space.nonzero;omega) old g.file.bank.link (fun _ h=>
    same _ (fencePin g.strips.pos h).1 (fencePin g.strips.pos h).2.1)

theorem transferred {h:Awake t sc u W y} (old:Index g)
    (same:∀i,g.R+298*physical u.n≤i→i<PortScanArena.limit u.n g.R→y.index i=x.index i)
    (ar:h.R=g.R) (cs:h.X.book.cs=g.X.book.cs) (lk:h.X.book.link=g.X.book.link)
    (sets:h.X.book.sets=g.X.book.sets): Index h := by
  unfold Index;rw [ar];exact (copied old same).rebook cs lk sets

theorem Frame.owned (m : Frame t u g.R x y) (wide : 128≤header t) (legal : u.Legal)
    (h : Owned g E label pts l xs) : Owned (resume g wide m) E label pts l xs := by
  refine ⟨m.resources wide legal h.toResources, Cached.keep
    (by have :=g.file.bank.space.nonzero;omega) h.cache g.file.bank.link ?_⟩
  intro i low
  obtain ⟨a,_,b⟩:=fencePin (R:=g.R) g.strips.pos low
  exact m.keep _ (by omega) (by unfold stop;omega) b

inductive Running (t : Table) (sc : Scalars P) (u : Input F P) (start : Program) : Active t sc u where
| enter {V:Book F P} {x:Ctrl F P} (g:Awake t sc u V x)
    {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P} {xs:List Nat}
    (r:Owned g E label pts l xs) (pc:x.pc=addr start) : Running t sc u start g.current

#print axioms transferred
#print axioms Frame.owned
end PortEpoch.Later.Selection
