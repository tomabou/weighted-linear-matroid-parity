import PortEpochSelectCache
import PortDeepRate
/-! In addition to the active ribbon, the cold-height transfer stores
the exact, unmasked heights of *every* live label. Dormant registry
entries cannot be substituted by values from the scheduling clock. -/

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

structure Secure (g:Awake t sc u V x) (E:Record) (label:Nat→Nat) (pts:List (Sample F P))
    (l:Log F P) (xs:List Nat) : Prop extends Owned g E label pts l xs where
  deep : PortDeep.Exact u.n g.R x g.X.line.desk g.X.book

theorem Frame.secure (m : Frame t u g.R x y) (wide : 128≤header t) (legal : u.Legal)
    (h : Secure g E label pts l xs) : Secure (resume g wide m) E label pts l xs := by
  refine ⟨m.owned wide legal h.toOwned,?_⟩
  intro i on
  have lift : ∀i,vault u.n g.R≤i → y.value i=x.value i:=by
    have w:=PortGauge.Trim.Yard.facts g.strips.pos
    have lo:64≤physical u.n:=by have pos:=g.strips.pos;unfold physical;omega
    intro j hj
    unfold vault at hj
    exact m.vals _ (by omega) (.inr (by omega))
  change key y (ptr (PortDeep.base (vault u.n g.R) (physical u.n)) i)=PortChart.Exit.Reopen.H g.X.book i
  rw [←h.deep i on]
  unfold key
  rw [lift _ (by unfold ptr PortDeep.base;omega),lift _ (by unfold ptr PortDeep.base;omega)]

theorem fromSame {h:Awake t sc u W y} (p:Secure g E label pts l xs) (ar:h.R=g.R)
    (book:h.X.book=g.X.book) (axes:h.X.line.desk.shelf.axes=g.X.line.desk.shelf.axes)
    (val:y.value=x.value) :
    PortDeep.Exact u.n h.R y h.X.line.desk h.X.book := by
  intro i mi
  rw [axes] at mi
  rw [ar,book,←p.deep i mi]
  unfold key
  rw [val]

inductive SecureRunning (t : Table) (sc : Scalars P) (u : Input F P) (start : Program) : Active t sc u where
| enter {V:Book F P} {x:Ctrl F P} (g:Awake t sc u V x)
    {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P} {xs:List Nat}
    (r:Secure g E label pts l xs) (pc:x.pc=addr start) : SecureRunning t sc u start g.current

#print axioms Frame.secure
#print axioms fromSame
end PortEpoch.Later.Selection
