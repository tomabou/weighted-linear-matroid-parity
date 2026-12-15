import WordFieldDonorActualStamped
import WordFieldDonorArchiveLink
import WordBootWeightInit
import PortChartGaugeOldReady

/-! Complete a real pivot-to-archive visit on the very same image.
The no-pivot route carries the zero token explicitly; the selected route
uses the dense token saved before the matrix dispatcher clobbers IX. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortChart.Exit.Reopen.Gauge
open PortChart.Exit.Reopen.Gauge.Heritage (selector)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt)
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Flat (fromAxis fromCut)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain finder archiveCmd Delta)
open WordBootAuxCPU (atPC)
open WordBootWeightInit (litAt)
open WordBootGate (save ownEnv)

set_option maxRecDepth 8500
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j i d N ret k : Nat} {xs : List Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H Y : File b} {pr : List Code}

theorem visitAfterPivot
    (pivot : Run C I pr ⟨σ,H⟩ (.step ⟨τ,Y⟩) k)
    (lay : fetch pr τ=.execute false archiveCmd)
    (current : Chain H.main N c xs (j+1))
    (cfg : Const H.env) (full : atReg H.env .terms N) (cut : atReg H.env .ti j)
    (old : Y.main=H.main) (aux : Y.aux=H.aux)
    (keep : ∀ reg : Reg, reg ≠ .outer → reg ≠ .inner → reg ≠ .tj → Y.env reg=H.env reg)
    (stamped : atReg Y.env .tj (d+1:Nat))
    (choice : finder c xs j=some i) (axisEq : fromAxis c d=i) :
    ∃ g n,Run C I pr ⟨σ,H⟩ (.step ⟨next τ,{Y with main:=g}⟩) (k+n) ∧
      n≤5+600*N ∧ Delta H.main g j ∧ Chain g N c (xs++[fromCut c j]) j ∧
      ({Y with main:=g} : File b).aux=H.aux := by
  have cfg' : Const Y.env := ⟨by unfold atReg at *;rw [keep .labels (by decide) (by decide) (by decide)];exact cfg.one,
    by unfold atReg at *;rw [keep .scale (by decide) (by decide) (by decide)];exact cfg.neg,cfg.space⟩
  have a : atReg Y.env .terms N := by
    unfold atReg at *;rw [keep .terms (by decide) (by decide) (by decide)];exact full
  have p : atReg Y.env .ti j := by
    unfold atReg at *;rw [keep .ti (by decide) (by decide) (by decide)];exact cut
  obtain ⟨g,n,r,bill,delta,renew⟩:=archiveAfter (C:=C) (I:=I) lay
    (old.symm ▸ current) cfg' a p stamped choice axisEq
  exact ⟨g,n,pivot.append r,bill,old ▸ delta,renew,aux⟩

theorem oldFinder (notNew : fromCut c j∉(contactAt c).x.harvest.board.new) :
    finder c xs j=none := by
  unfold finder selector Spine.first Spine.pick
  rw [ite_eq_right notNew]

def oldVisitCode : List Code := [.lit .tj 0,.execute false archiveCmd]

theorem visitRetained (fit : Small b (ret+1))
    (lit : pr.getD ret (.ordinary .abort)=.lit .tj 0)
    (op : pr.getD (ret+1) (.ordinary .abort)=.execute false archiveCmd)
    (current : Chain H.main N c xs (j+1))
    (cfg : Const H.env) (full : atReg H.env .terms N) (cut : atReg H.env .ti j)
    (notNew : fromCut c j∉(contactAt c).x.harvest.board.new) :
    ∃ g n,Run C I pr (atPC σ H ret)
      (.step (atPC σ {save H .tj 0 with main:=g} (ret+2))) n ∧
      n≤6+600*N ∧ Delta H.main g j ∧ Chain g N c (xs++[fromCut c j]) j := by
  let Y:=save H .tj 0
  have zero := litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (fit.down (by omega)) lit
    (nat_fits (small_zero : Small b 0))
  have cfg' : Const Y.env :=
    ⟨one_saved (j:=.tj) (k:=0) cfg.one (by decide),one_saved (j:=.tj) (k:=0) cfg.neg (by decide),cfg.space⟩
  have t : fetch pr (go σ (ret+1))=.execute false archiveCmd := by
    simpa only [fetch,go,idx_eq fit] using op
  have tz : atReg Y.env .tj 0 := ownEnv H _ (nat_fits (small_zero : Small b 0))
  obtain ⟨g,n,r,bill,delta,ready⟩:=archiveOld (C:=C) (I:=I) (H:=Y) t current cfg'
    (one_saved (j:=.tj) (k:=0) full (by decide)) (one_saved (j:=.tj) (k:=0) cut (by decide)) tz (oldFinder notNew)
  have nx : next (go σ (ret+1))=go σ (ret+2) := by
    simp only [next,go,idx_eq fit,Nat.add_assoc,show (1:Nat)+1=2 by decide]
  rw [nx] at r
  exact ⟨g,1+n,.more zero r,by omega,delta,ready⟩

#print axioms visitAfterPivot
#print axioms visitRetained
end WordRAM.FieldCPU.DonorScan
