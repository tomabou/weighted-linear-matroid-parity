import PortEpochReinstall
/-! Permutation-certified, physically computed cross-root support.
Only the fixed table t occurs in the emitted program. No evaluation of
the proof-only history, and no scan over cut masks per requested word. -/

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


def readWalk (t : TensorBlocks.Table) := PortShadow.stamp t ;;ₚ select t

theorem run (h₀ : Accept t sc u R x h s rr routes f past) :
    ∃ y, Runs sc u (readWalk t) x y (3000*(physical u.n*physical u.n)) ∧
      Made t u R x y h s rr routes f past := by
  have a:=h₀.ready.plan
  have d:=zone a
  obtain ⟨v,r,m⟩:=PortShadow.stampRun sc a.space a.arena a.size
  have k : Frame t u x v :=
    ⟨⟨m.field,m.res,fun i _=>congrFun m.val i⟩,fun i b _ e g=>m.index _ (by omega) e g⟩
  have next : Accept t sc u R v h s rr routes f past :=
    ⟨h₀.contact,h₀.busy,h₀.archive,k.ready h₀.ready,k.hooks d h₀.hooks,k.loc d h₀.loc,
      (k.win d).trans h₀.win⟩
  obtain ⟨y,t₁,w,order⟩:=selectRun next
  have c : Frame t u x y :=
    ⟨k.toSame.trans w.toSame,fun i a b p q=>(w.same i a b).trans (k.same i a b p q)⟩
  have l:=d.large;have e:=d.roster;have p:=d.pool;have hi:=d.page
  refine ⟨_,(r.seq t₁).mono ?_,c.ready h₀.ready,c.hooks d h₀.hooks,c.loc d h₀.loc,
    (w.same _ (by omega) (by omega)).trans m.old,
    (w.same _ (by omega) (by omega)).trans m.order,
    ⟨_,order,w.data,w.len⟩,c⟩
  have n:=(extentBound a.space a.arena).1
  have big:=Nat.le_mul_of_pos_left (physical u.n) n
  omega

#print axioms run

end PortEpoch.Physical.Reader

