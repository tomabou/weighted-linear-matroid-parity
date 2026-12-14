import PortEpochSelectGuarded
import PortEpochFreshRange
import PortChartRecutOrdinary
import PortChartRecutFrames
import PortStripsCache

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


theorem stocked (h:Secure g E label pts l xs) (legal:u.Legal) :
    ∃ k ys,xs=k::ys:=by
  cases xs with
  | nil => exact False.elim (h.nonempty legal rfl)
  | cons k ys => exact ⟨k,ys,rfl⟩

theorem beforePress (h:Secure g E label pts l (k::xs)) (wide:128≤header t)
    (win:pair x=(i,j)) :
    ∃ y,Runs sc u (stash t) x y (220*physical u.n+67) ∧ Frame t u g.R x y ∧
      pair y=(i,j) ∧ y.index (scratch u.n g.R)=2*k:=by
  obtain ⟨y,q,m,old,saved⟩:=stashRun sc g.file.plan wide h.stock.stored
  have hi:=(PortRole.space g.file.plan.arena wide).2.2
  refine ⟨y,q,⟨m.protect wide,?_,fun _ _ _=>congrFun m.val _⟩,?_,saved k xs rfl⟩
  · intro i lo at' _
    by_cases lt:i<PortStrips.base u.n g.R
    · exact m.keep i (by omega) (.inl lt)
    rcases at' with small|large
    · exact old i (by omega) small
    exact m.keep i (by omega) (.inr large)
  unfold PortClockShift.pair
  rw [m.keep 106 (by omega) (by unfold PortStrips.base;omega),
      m.keep 107 (by omega) (by unfold PortStrips.base;omega)]
  exact win

abbrev donors (g:Awake t sc u V x) (i j:Nat) :=
  (observed g.d g.ds (g.X.line.desk.indexedFork i j) (physical u.n)).length

abbrev RecutAt (g:Awake t sc u V x) (i j k:Nat)
    (v y:Ctrl F P) (s₁ s₂:Store F) (xs:List Nat) (p q:Nat) :=
  Printed t u g.R g.X.line g.d g.ds g.X.book (g.X.line.desk.indexedFork i j)
    k v y g.s s₁ s₂ g.r xs p q V

def press (a:Recipe .rect (2*K) (4*K+1)):=stash a.tab ;;ₚ routine a false

variable {g₀:Awake a₀.tab sc u V x}

theorem pressRun (legal:u.Legal) (wide:128≤header a₀.tab)
    (h:Secure g₀ E label pts l (k::xs)) (win:pair x=(i,j))
    (hit:g₀.X.line.desk.meet=some (i,j))
    (same:g₀.X.line.desk.ancestorAt i=g₀.X.line.desk.ancestorAt j) :
    ∃ y z s₁ s₂ p q,
      Runs sc u (press a₀) x z ((220*physical u.n+67)+routineFee a₀ u.n (donors g₀ i j) p q) ∧
      Frame a₀.tab u g₀.R x y ∧ pair y=(i,j) ∧ y.index (scratch u.n g₀.R)=2*k ∧
      RecutAt g₀ i j k y z s₁ s₂ xs p q ∧ z.index (scratch u.n g₀.R)=2*k:=by
  obtain ⟨y,save,m,won,stored⟩:=beforePress h wide win
  have ready:=m.secure wide legal h
  obtain ⟨z,s₁,s₂,p,q,run,n⟩:=ordinaryRun a₀ (resume g₀ wide m)
    ready.toResources ready.deep hit same wide won
  exact ⟨y,z,s₁,s₂,p,q,save.seq run,m,won,stored,n,
    (n.stash (resume g₀ wide m).file.plan.arena).trans stored⟩

#print axioms pressRun
end PortEpoch.Later.Selection
