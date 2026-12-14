import PortEpochSignal
import PortChartGaugeYardGate
/-! The control stamps are outside the hardware, roster, fresh tape,
queue, retained role/owner arrays, and reset-sensitive storage. -/

namespace PortEpoch.Physical.Reader
open Lean.Grind ParityCode ParityPrice ParityMachine
open PortChart hiding physical
open PortBill (physical)
open PeelArray (Block)
open PortChart.Exit (Harvest)
open ParityBud (ends)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P}
  {i j k r N n A B T R g q p : Nat} {L M : List Nat}

open PortChart.Replay (hop)
open PortController (grand)
open ForestLine.Executable (Desk)
open PortEpoch.Physical.Sparse
open PortArm (slot owner pointer Directory)
variable {a : Desk F P}

open PortChart.Exit (Books)
variable {w : Books P} {S U V J : Nat} {lst ks : List Nat}

open PortGauge.Trim.Yard.Files (Home rootCell links)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena mark)
open PortRefresh (Plan)
open PortScrub (atStep atRun Step)
open StencilPort (header)
open PortFreshBank (Space)
open PortChart.Replay (Untouched)
open PortRoster (Roster)
open ParityPriceDigits (count)
variable {h : Harvest F P} {t : TensorBlocks.Table} {rr : Roster}
  {f past : Nat→Nat} {s : FiveStore.Store F} {routes : Nat→List Nat} {storage : Nat→Nat→List Nat}

open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Authority)
open PortGauge.Trim.Yard.Files (priceAt masks)
open PortGauge.Reroll (control)
open PortFreshBank (top)
open PortArm.Donor (Tagged)
open PortSeat (Locator Hooks)

structure Zone (t : TensorBlocks.Table) (u : Input F P) (R : Nat) (x : Ctrl F P) : Prop where
  floor : 49≤header t
  lo : header t+1<archive t u.n
  room : archive t u.n+6≤queueBase t u
  large : 128≤queueBase t u
  roster : queueBase t u+2*physical u.n≤extent t u
  pool : extent t u+physical u.n≤top t u
  start : top t u+8≤R
  page : top t u+8≤control t u.n
  slots : control t u.n+16<R+32*physical u.n
  root : R+32*physical u.n≤x.index (header t+1)
  ceiling : R+32*physical u.n≤vault u.n R

theorem zone (p : Plan t u R x rr a) : Zone t u R x := by
  have sp:=p.space
  have ar:=p.arena
  have z:=PortGauge.Trim.Yard.low sp
  obtain ⟨pos,_,lo,cap⟩:=extentBound sp ar
  have high:=ar.above
  have pre:=PortFreshBank.before t u
  have hn := Nat.lt_of_lt_of_le sp.legal.1 sp.legal.2
  obtain ⟨s,b,l⟩:=PortGauge.Trim.Yard.fence R hn
  have cost:=PortGauge.Trim.Yard.facts hn
  have q:=ar.safe
  unfold PortGauge.Trim.Yard.endBox at b
  refine ⟨pre.1,pre.2.1,by unfold queueBase PortChart.flags;omega,lo,?_,?_,high,by omega,?_,
    by omega,by unfold vault;omega⟩
  · unfold extent positions physical;omega
  · unfold top PortFreshBank.base;omega
  · rw [PortGauge.Reroll.controlEq]
    unfold queueBase PortChart.flags archive physical at cap
    unfold physical
    omega

theorem Frame.high (c : Frame t u x y) (d : Zone t u R x) (j : Nat)
    (hi : R+32*physical u.n≤j) : y.index j=x.index j := by
  obtain ⟨_,_,_,b,e,f,g,_,a,_,_⟩:=d
  exact c.same _ (by omega) (by omega) (by omega) (by omega)

theorem Frame.win (c : Frame t u x y) (d : Zone t u R x) :
    (y.index 106,y.index 107)=(x.index 106,x.index 107) := by
  obtain ⟨_,_,_,b,e,f,_,a,_,_,_⟩:=d
  rw [c.same 106 (by omega) (by omega) (by omega) (by omega),
    c.same 107 (by omega) (by omega) (by omega) (by omega)]

theorem Frame.held (c : Frame t u x y) (d : Zone t u R x) (j : Nat)
    (low : j<10 ∨ 49≤j)
    (side : j<queueBase t u ∨ extent t u≤j ∧ j≤top t u+1) :
    y.index j=x.index j := by
  obtain ⟨_,_,_,_,e,f,_,a,_,_,_⟩:=d
  exact c.same _ low (by omega) (by omega) (by omega)

theorem Frame.live (c : Frame t u x y) (d : Zone t u R x) (q : PortClip.Live t u s x) :
    PortClip.Live t u s y := by
  apply StencilPivotWindow.keep q
  · intro i h
    change i<7 ∨ i=9 ∨ (header t≤i ∧
      i<StencilPivotCursor.key (StencilStartup.directory t u.n) (64*u.n)) ∨
      x.index (header t+1)≤i at h
    have b:=(PortRoster.regions t u).terminal
    rcases h with h|h|h|h
    · exact c.held d i (.inl (by omega)) (.inl (by have:=d.large;omega))
    · exact c.held d i (.inl (by omega)) (.inl (by have:=d.large;omega))
    · exact c.held d i (.inr (by have:=d.floor;omega)) (.inl (by have:=d.room;omega))
    · exact c.high d i (Nat.le_trans d.root h)
  intro j _
  exact congrFun c.field j

#print axioms Frame.live
#print axioms zone

end PortEpoch.Physical.Reader

