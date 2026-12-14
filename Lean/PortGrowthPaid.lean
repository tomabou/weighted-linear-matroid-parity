import PortGrowthDebit
import PortGrowthRepair
import PortShadowPaid
/-! Place one normal birth, counted archive update, sweep and continuation at one site. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice ParityRectRun ParityMachine
open PortBill (physical cost)
open PortPrefix (Book Certified Extends size spent diff)
open PortClip (normalFee whole)
open PortPulseRetire (retired)
open PortChart (Cmd Runs)
open PortChart.Exit.Sweeper.Driver (price)
open RollKernel (Recipe)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {k c b γ : Nat} {ds : List Nat} {v z : Book F P} {op : FiveStore.Op F}
  {u : Input F P} {sc : Scalars P} {x y z' : Ctrl F P}

def archiveSite (a : Recipe .rect (2*k) (4*k+1)) (seed : Cmd)
    (left : Program) (done : Nat) (right : Program) (scrub finish : Cmd) :=
  install a seed left ((PortShadow.pressFiles a ;;ₚ scrub) ;;ₚ finish) done right

theorem archiveRepair (a : Recipe .rect (2*k) (4*k+1)) (seed scrub finish : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (old : Certified u.m u.n v)
    (mid : Certified u.m u.n (retired (PortClip.append v op b) ds γ))
    (new : Certified u.m u.n z)
    (more : Extends (retired (PortClip.append v op b) ds γ) z)
    (pc : x.pc=beginAt a seed left)
    (press : Runs sc u (PortShadow.pressFiles a) x y
      (2242*physical u.n+522+whole a u.n ds.length (normalFee a u.n b) γ))
    (writeCount : Nat)
    (repair : Runs sc u scrub y z' (1024*physical u.n+price a.tab (FiveBound.width u.n) writeCount))
    (J : Nat) {last : Ctrl F P} (tailRun : Runs sc u finish z' last (J*physical u.n))
    (one : FiveStoreBudget.credit op=1) (hn : 0<u.n) (hc : archiveMinimum a J≤c) (deg : Nat)
    (payRepair : writeCount=0 ∨ price a.tab (FiveBound.width u.n) writeCount≤
      cost (diff (spent u.n z) (spent u.n (retired (PortClip.append v op b) ds γ)))
        (PortResidual.tariff a c deg u.n))
    {post : Ctrl F P→Prop} (out : post (jump last done)) :
    let program := archiveSite a seed left done right scrub finish
    size v<size z ∧ PortNative.Step a ret (front a seed reject program)
      (back a seed reject ret program gap tail) sc u c deg v z
      (diff (spent u.n z) (spent u.n v)) x post := by
  intro program
  obtain ⟨n,replay,cap⟩ := segment a seed reject ret done left right gap tail ((press.seq repair).seq tailRun) pc
  have budget := archivePay a hn J hc deg one old mid new more writeCount payRepair
  have ⟨ext,grow⟩ := PortClip.composite v op ds b γ
  refine ⟨Nat.lt_of_lt_of_le grow (sizeNondec more),.embedded new (extendsTrans ext more)
    replay (Nat.le_trans cap (Nat.le_trans (by unfold physical;omega) budget)) out⟩

#print axioms archiveRepair

end PortCue
