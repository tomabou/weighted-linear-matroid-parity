import PortOwnerTrimCarrier

namespace PortOwnerView.Arm
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books Network)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault roof)
open PortGauge.Trim.Yard.Files (Home priceAt rootCell zeroCell)
open PortGauge.Trim.Yard.Files.Repair (Registry Safe Ready spare)
open PortGauge.Trim.Yard.Files.Repair
open PortFreshBank (top)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortEpoch.Physical.Door (putAside pickUp putAsideRun pickUpRun perSide locker keepers Saved)
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R k : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {d : Desk F P} {ms : Nat→Option Nat} {f past : Nat→Nat}

def settleCuts (t : Table) := ((putAside t ;;ₚ Remove.cmd t) ;;ₚ Forge.cmd t) ;;ₚ pickUp t
def settleCutsFee (n : Nat) := ((perSide n+1100*physical n)+2200*physical n)+perSide n

structure Trimmed (x y : Ctrl F P) (n R : Nat) : Prop where
  indices : ∀i,spare R (vault n R) (physical n) i →
    i<locker R (physical n) ∨ locker R (physical n)+10≤i → y.index i=x.index i
  registers : ∀i∈keepers,y.index i=x.index i
  values : ∀i,i<vault n R ∨ vault n R+8*physical n≤i → y.value i=x.value i
  fields : y.field=x.field
  result : y.result=x.result

theorem TrimCarrier.settle (sc : Scalars P) (a : TrimCarrier t u R x s rr w d ms f past)
    (mk : k∈w.cs) (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k)
    (nw : Network u d ms (forgetKey w k)) :
    ∃ y,Runs sc u (settleCuts t) x y (settleCutsFee u.n) ∧
      Ready t u R y s rr (forgetKey w k) d ms f past ∧ Trimmed x y u.n R := by
  have hn:=Nat.lt_of_lt_of_le a.plan.space.legal.1 a.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn a.home.short R
  have big:=sp.upper
  have pos:=sp.nonzero
  obtain ⟨p,save,park⟩:=putAsideRun sc a.plan.space a.plan.arena a.plan.size
  have parked := a.parked (parkedTrimFrame park)
  have ptr' : p.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k := by
    rw [park.same _ (by unfold zeroCell;omega) (.inl (by unfold zeroCell locker;omega)),ptr]
  obtain ⟨q,drop,dropFrame,gone⟩:=parked.delete sc mk ptr'
  obtain ⟨r,forge,forgeFrame,forged⟩:=Forge.readyRun sc gone.plan gone.live gone.tags nw gone.reg gone.home
  have old : Saved x r (locker R (physical u.n)) keepers := by
    intro i hi
    have small: i<10 := hi
    have spot:spare R (vault u.n R) (physical u.n) (locker R (physical u.n)+i) := by
      unfold spare locker rootCell
      omega
    exact (forgeFrame.keep _ spot).trans ((dropFrame.keep _ spot).trans (park.stash _ hi))
  obtain ⟨y,recall,recallFrame,held⟩:=pickUpRun sc forged.plan.space forged.plan.arena forged.plan.size old
  have final := (raisedTrimFrame recallFrame).ready forged
  refine ⟨y,((save.seq drop).seq forge).seq recall,final,?_,held,?_,
    recallFrame.field.trans (forgeFrame.field.trans (dropFrame.field.trans park.field)),
    recallFrame.res.trans (forgeFrame.res.trans (dropFrame.res.trans park.result))⟩
  · intro i region clean
    exact (recallFrame.same _ (by have:=region.1;omega)).trans
      ((forgeFrame.keep _ region).trans ((dropFrame.keep _ region).trans
        (park.same _ (by have:=region.1;omega) clean)))
  intro i e
  exact (congrFun recallFrame.val i).trans
    ((forgeFrame.val _ e).trans ((dropFrame.val _ e).trans (congrFun park.value i)))

#print axioms TrimCarrier.settle
end PortOwnerView.Arm
