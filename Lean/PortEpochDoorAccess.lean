import PortEpochDoorLink
import PortEpochDoorAxes
import PortOwnerFrame
/-! One physical release preamble. No old-page or child-list reconstruction;
the direct-child descriptor strip and bitmap are unchanged. -/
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

open PortOwnerView (AwakeView)
namespace Awake



open PortChart.Exit.Station (father)
open PortSeat (handle)

def access (t:TensorBlocks.Table) :=
  connected ;;ₚ ranges t ;;ₚ pieces ;;ₚ block [.mov 24 43,.mov 26 44]

theorem accessRun (a : RoundInvariant sc u old w routes storage)
    (v : AwakeView old.desk d old.mark ds)
    (b : Valid t u R x s rr (w.tick old.desk old.mark δ) (d.bump δ) ds f past)
    (m:k∈w.cs) (pay : w.falling old.desk old.mark k=true)
    (entry:x.index 42=mark u.n R)
    (ptr : x.index (zeroCell R (physical u.n))=priceAt (vault u.n R) f k)
    (door:x.index (PortOwnerView.index R (physical u.n)+1)=
      vault u.n R+8*(physical u.n*physical u.n)) :
    ∃y,Runs sc u (access t) x y (240*physical u.n+112) ∧ Quiet x y 10 45 ∧
      y.index 24=x.index 24 ∧ y.index 26=x.index 26 ∧
      y.index 41=x.index 41 ∧ y.index 42=x.index 42 ∧
      y.index 32=father old.desk (w.stalk k) ∧
      y.index 33=old.desk.s.entry (w.stalk k) ∧ y.index 34=w.tip k ∧
      y.index 35=2*grand u ∧ y.index 36=vault u.n R ∧
      y.index 37=vault u.n R+8*(physical u.n*physical u.n) ∧
      y.index 38=PortShadow.base u.n R ∧ y.index 39=extent t u ∧
      y.index 40=handle u.n R := by
  obtain ⟨_,_,low,space⟩:=extentBound b.plan.space b.plan.arena
  have top : 128≤R:=by omega
  obtain ⟨z,e,p,eq41,eq42,eq43,eq44,fa,ga,tip⟩:=connectedRun a v b m pay entry ptr
  have fr : Clean x z:=⟨p.vals,p.field,p.res,fun _ _=>p.same _ (by omega)⟩
  obtain ⟨j,g,l,eq35,eq39,keep⟩:=rangesRun sc (fr.space b.plan.space)
  have f₀:Quiet x j 10 45:=p.trans ⟨l.vals,l.field,l.res,fun _ _=>l.same _ (by omega)⟩
  obtain ⟨i,r,h,b36,b37,b38,b40,fix⟩:=piecesRun sc u
      ((f₀.same 1 (by decide)).trans b.plan.size)
      ((keep _ (by decide) (by decide) (by decide)).trans eq42)
      top ((f₀.same _ (by unfold rootCell;omega)).trans b.reg.base)
      ((f₀.same _ (by unfold PortOwnerView.index;omega)).trans door)
  have prior (q:Nat) (l:21<q ∧ (q<35∨40<q)) : i.index q=z.index q:=
    (fix _ (by omega) (by omega)).trans (keep _ (by omega) (by omega) (by omega))
  let y:=after sc i [.mov 24 43,.mov 26 44]
  have t₀:Quiet i y 24 27:=qblock sc i _ (by decide)
  have t₁:Runs sc u (block [.mov 24 43,.mov 26 44]) i y 2:=straight sc u i _
  have trans (q:Nat) (l:31<q ∧ (q<35∨40<q)) : y.index q=z.index q:=
    (t₀.same _ (by omega)).trans (prior _ (by omega))
  exact ⟨y,(e.seq (g.seq (r.seq t₁))).mono (by omega),
    f₀.trans ⟨t₀.vals.trans h.vals,t₀.field.trans h.field,t₀.res.trans h.res,fun i j=>
      (t₀.same _ (by omega)).trans (h.same _ (by omega))⟩,
    (prior 43 (by decide)).trans eq43,(prior 44 (by decide)).trans eq44,
    (trans _ (by decide)).trans eq41,(trans _ (by decide)).trans (eq42.trans entry.symm),
    (trans _ (by decide)).trans fa,(trans _ (by decide)).trans ga,(trans _ (by decide)).trans tip,
    (t₀.same _ (by decide)).trans ((fix _ (by decide) (by decide)).trans eq35),
    (t₀.same _ (by decide)).trans b36,(t₀.same _ (by decide)).trans b37,
    (t₀.same _ (by decide)).trans b38,
    (t₀.same _ (by decide)).trans ((fix _ (by decide) (by decide)).trans eq39),
    (t₀.same _ (by decide)).trans b40⟩

#print axioms accessRun
end Awake
end Bit
end PortEpoch.Physical.Reader
