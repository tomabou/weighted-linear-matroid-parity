import PortEpochDoorTip
import PortEpochDoorPort
import PortEpochDoorVisible
/-! Prime real-only intersection and add the retiring tip before
testing child descriptors.  Allocate no space indexed by query count. -/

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

open PortGauge.Trim.Yard.Files (zeroCell Saved)
open PortOwnerView (View)
open ForestLine.Executable (Frontline Book)
open PortChart.Exit (RoundInvariant)
namespace Bit
variable {old : Frontline F P} {d : Desk F P} {ds : Nat→Option Nat} {δ : Lex P}
open PortOwnerView (Floor layer atlas)
open PortChart.Exit.Reopen (Shell)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
variable {C Z : Nat}

variable {M₀ : Nat}

def prime := prep ;;ₚ selectTip ;;ₚ one 17
structure Band (x y:Ctrl F P) (p n N : Nat) : Prop extends Same x y where
  hold : ∀i,i<10∨49≤i→i<p+n∨p+N≤i→y.index i=x.index i
  small : ∀i,35≤i→i<47→y.index i=x.index i

theorem primeRun (sc:Scalars P) (u:Input F P)
    (sz : x.index 1=physical u.n) (inputs : x.index 42=mark u.n R)
    (tgt:x.index 41=p) (size:x.index 44=n) (base:128≤p)
    (lo : p+physical u.n≤R)
    (pointer : x.index (zeroCell R (physical u.n))=S)
    (data : Saved x (physical u.n) S M₀ T U w k q)
    (lc : 128≤S) (lm : 128≤M₀) (bounds:Limits w k n (physical u.n)) :
    ∃ y,Runs sc u prime x y (56*physical u.n+28) ∧ Band x y p n (physical u.n) ∧
      y.index 13=(w.link k).1 ∧ y.index 10=0 ∧ y.index 47=p ∧ y.index 48=p+n ∧
      ∀i,i<physical u.n→(y.index (p+i)≠0 ↔ x.index (p+i)≠0 ∨ i=w.tip k) := by
  obtain ⟨z,s,v,f,h,g,r,o,ep,sp⟩:=prepRun sc u tgt size
  have copy : Saved z (physical u.n) S M₀ T U w k q :=
    data.move (fun _ _ _=>g _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun _ _ _=>g _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (by unfold PortGauge.Deck.value;rw [v])
  have head : 128≤z.index 23:=by omega
  obtain ⟨a,b,c,atTip,first⟩:=selectTipRun sc u
    ((g 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sz)
    ((g 42 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs)
    r head (by omega)
    ((g _ (by unfold zeroCell;omega) (by unfold zeroCell;omega) (by unfold zeroCell;omega)
      (by unfold zeroCell;omega) (by unfold zeroCell;omega)).trans pointer)
    copy lc lm bounds.low
  have atP: a.index 47=p:=(c.keepLow head 47 (by decide) (by decide)).trans ep
  have tip:=tipFits bounds
  obtain ⟨y,t,d,l,m⟩:=oneRun sc u 17 (by decide) (by decide) base atP atTip tip.1 tip.2
  have small : ∀i,35≤i→i<47→y.index i=x.index i:=by
    intro i h j
    rw [d.base base _ (by omega) (by omega),c.keepLow head _ (by omega) (by omega),
      g _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have keep : ∀i,i<10∨49≤i→i<p+n∨p+physical u.n≤i→y.index i=x.index i:=by
    intro i h j
    rw [d.keep _ (by omega) j,c.keep _ (by omega) (by omega) (by omega)
      (by rw [c.endAt];simp;omega),g _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  refine ⟨_,(s.seq (b.seq t)).mono (by omega),
    ⟨((show Same x z from ⟨f,h,fun i _=>congrFun v i⟩).trans c.toSame).trans
      ⟨d.field,d.res,fun i _=>congrFun d.vals i⟩,keep,small⟩,
    (l _ (by decide) (by decide)).trans first,
    (d.base base _ (by decide) (by decide)).trans ((c.keepLow head 10 (by decide) (by decide)).trans r),
    (d.base base _ (by decide) (by decide)).trans atP,
    (d.base base _ (by decide) (by decide)).trans ((c.keepLow head 48 (by decide) (by decide)).trans sp),?_⟩
  intro i hit
  rw [m i hit,c.high _ (by omega),g _ (by omega) (by omega) (by omega) (by omega) (by omega)]

#print axioms primeRun
end Bit
end PortEpoch.Physical.Reader
