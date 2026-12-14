import PortChartSignedConclude

/-! Signed/cap early exit from a physically prepared task, including
preservation of the clone gap, score cells, and low-register ABI. -/
namespace PortChart.Cutoff
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex)
open TensorBlocks (Table)
open StencilPort (header)
open PortWorld (Init Request zone clone series firstHeads reserve reserveFee Hit Link Padded)
open PortRecordBank (Trees)
open PortScanSort (levels)
open PortScanTariff (packet)
open PortLaneProofBill (orient)
open PortLaneProofDeadline (packed)
open PortWorldActual (task value warm config bill)
open PortWorldDeadline (SafeYard checkedOrder)
open PortLaneSceneDeadline (Saved)
open PortGauge.Trim.Yard (vault beforeVault gap fence)
open ForestLine.Executable (Desk)
open PortStrips (Shadow Parked)
open PortSignedCap (contactTime)
open PortClockShift (snapshot snapshotRun)
open PortRefresh (fetchRun fetchCost)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : Request t price D x} {cap : Option (Lex P)} {u : Input F P} {sc : Scalars P}

open PortBill (physical)
open PortWorld (reserveRun)

theorem fireRun (p : Padded prior y trees) (wide : 128≤header t)
    (marks : PortCold.Sealed y) (old : Preloaded y cap) :
    ∃ z,Runs D.sc D.u (fire t cap.isSome) y z (fireFee prior cap) ∧
      Decoded prior.desk D.u.n cap z ∧
      Link t D.u (x.index 2) y z ∧ Shadow D.u.n (x.index 2) y z ∧
      Parked D.u.n (x.index 2) y z := by
  obtain ⟨j,r,k,g⟩ := reserveRun p wide marks
  have stored : Preloaded j cap := by
    intro v m
    unfold PriceBank.read
    rw [g.val]
    exact old _ m
  obtain ⟨c,l,picked,shield,tape,shadow,_,kept⟩ := headGuard k wide stored
  have loaded : Preloaded c cap := by
    intro v m
    rw [← stored _ m]
    change (⟨c.value 16,c.value 17⟩:Lex P)=⟨j.value 16,j.value 17⟩
    have := PortWorld.headerLow prior
    rw [shadow _ (by decide) (by omega),shadow _ (by decide) (by omega)]
  obtain ⟨z,m,q,readout⟩:=finish picked loaded
  have near : PortRefresh.cold D.u.n (x.index 2)=(zone prior).R :=
    (PortRefresh.reserved (queueBase t D.u) (x.index 2) D.positive).1
  have read : Link t D.u (x.index 2) j c :=
    ⟨shield,fun i lo hi=>tape _ lo (Nat.lt_of_lt_of_le hi (Nat.le_of_eq near))⟩
  refine ⟨z,(r.seq l).seq m,readout,((g.link wide).trans read).trans (q.link wide _ _),?_,?_⟩
  · have hi : 64≤PortBill.physical D.u.n := by unfold PortBill.physical;have := D.positive;omega
    intro i a b
    rw [q.vals i (by omega),shadow i (by omega)
      (by rw [←near];unfold PortRefresh.cold;omega),g.val]
  intro i h
  have ge := (h.left D.positive).2
  rw [q.keep i (by omega),q.vals i (by omega)]
  have a : c.index i=j.index i ∧ c.value i=j.value i := by
    rcases h with ⟨lo,up⟩|⟨lo,up⟩
    · have small : i<(zone prior).R := by
        rw [←near];unfold PortRefresh.cold;omega
      exact ⟨tape i ge small,shadow i (by omega) small⟩
    · exact kept i lo up
  exact ⟨a.1.trans (g.keep i (by omega)),a.2.trans (congrFun g.val i)⟩

#print axioms fireRun
end PortChart.Cutoff
