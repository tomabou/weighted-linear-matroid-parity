import PortEpochDoorResult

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


def punch := block [.get 19 35,.save 24 19,.inc 24]
def pointerIf := route ;;ₚ equal 14 15 punch (equal 14 16 punch skip)
def tick4 := block [.inc 35,.inc 35,.inc 35,.inc 35]
def pickAll := loop (.le 46 35) (pointerIf ;;ₚ tick4)

structure Printed (x y : Ctrl F P) (list : List Nat) : Prop where
  val:y.value=x.value
  field:y.field=x.field
  res:y.result=x.result
  next:y.index 24=x.index 24+list.length
  data:Block y.index (x.index 24) list
  keep:∀i,i<11∨36≤i∨i=28→i<x.index 24 ∨ y.index 24≤i→y.index i=x.index i

theorem punchRun (sc:Scalars P) (u:Input F P)
    (head:128≤x.index 24) (_v:128≤x.index 35) (ptr:x.index (x.index 35)=S) :
    ∃y,Runs sc u punch x y 3 ∧ Printed x y [S] ∧ y.index 35=x.index 35:=by
  let a:=setI x 19 S
  let b:=setI a (x.index 24) S
  let y:=setI b 24 (x.index 24+1)
  have lead : a.index 24=x.index 24:=rfl
  have end₀ : y.index 24=x.index 24+1:=rfl
  have code : Runs sc u punch x y 3:=by
    have h:=straight sc u x [.get 19 35,.save 24 19,.inc 24]
    have first:act sc x (.get 19 35)=a:=by rw [act,ptr]
    have second:act sc a (.save 24 19)=b:=rfl
    have third:act sc b (.inc 24)=y:=by
      change setI b 24 (b.index 24+1)=_
      rw [show b.index 24=a.index 24 from set_ne _ _ (by omega),lead]
    rw [after,first,after,second,after,third] at h
    exact h
  have keep (i:Nat) (h:i≠19∧i≠24∧i≠x.index 24) : y.index i=x.index i := by
    unfold y b a
    rw [set_ne _ _ h.2.1,set_ne _ _ h.2.2,set_ne _ _ h.1]
  refine ⟨_,code,⟨rfl,rfl,rfl,end₀,⟨?_,trivial⟩,fun _ _ _=>keep _ (by omega)⟩,keep _ (by omega)⟩
  rw [show y.index (x.index 24)=b.index (x.index 24) from set_ne _ _ (by omega)]
  exact set_eq _ _ _

variable {ask : Nat→Bool}

theorem pointerRun (sc:Scalars P) (u:Input F P) (lo:128≤p)
    (h : Label x p N w j (x.index 35) (ask j))
    (ptr:x.index (x.index 35)=S) (safe:128≤x.index 24) :
    ∃ y, Runs sc u pointerIf x y 23 ∧ Printed x y (if ask j then [S] else []) ∧
      y.index 35=x.index 35 := by
  obtain ⟨z,r,q,c⟩:=routeRun sc u lo h
  have spot:=h.bound
  have hold : z.index 35=x.index 35:=q.same _ (by decide)
  have pos : z.index 24=x.index 24:=q.same _ (by decide)
  by_cases emit:ask j=true
  · obtain ⟨y,m,g,e⟩:=punchRun sc u (x:=z) (S:=S) (by omega) (by omega)
      (by rw [hold,q.same _ (by omega),ptr])
    rw [ite_eq_left emit]
    refine ⟨_,?_,⟨g.val.trans q.vals,g.field.trans q.field,g.res.trans q.res,
      by rw [g.next,pos],by rw [←pos];exact g.data,
      fun i d v=>(g.keep _ d (by omega)).trans (q.same _ (by omega))⟩,e.trans hold⟩
    by_cases same:z.index 14=z.index 15
    · exact (r.seq (Runs.eq same m _)).mono (by omega)
    exact (r.seq (Runs.ne same (Runs.eq ((c.mp emit).resolve_left same) m _) _)).mono (by omega)
  have no:z.index 14≠z.index 15:=fun e=>emit (c.mpr (.inl e))
  have no₂:z.index 14≠z.index 16:=fun e=>emit (c.mpr (.inr e))
  rw [ite_eq_right emit]
  exact ⟨_,(r.seq (Runs.ne no (Runs.ne no₂ (Runs.skip _ _ _) _) _)).mono (by omega),
    ⟨q.vals,q.field,q.res,pos,trivial,fun _ _ _=>q.same _ (by omega)⟩,hold⟩

#print axioms pointerRun
end Bit
end PortEpoch.Physical.Reader
