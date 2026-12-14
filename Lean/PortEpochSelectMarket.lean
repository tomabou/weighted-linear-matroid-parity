import PortEpochSelectWeak
namespace PortStrips
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read Word
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortRoster (Roster)
open PortScanArena (Arena Protected mark)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PortClockShift (code)
open ParityGuard (Role)
open PeelArray (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {u : Input F P}
  {R n i j k p q l m : Nat} {xs ys : List Nat} {r : Roster} {a : Desk F P}
open PortOrder (Emit spare pick pickRun)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {φ : Role} {ρ : Nat → Role}

open PortOrder (Pass Track)
open PortZero (lanes Queue)
variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRefresh (Plan Prices Filled tail)
open PortOrder (Word Quiet endAt commands commandsRun)
open PortChart.Replay (jumped)
open PortZero (root)
variable [DecidableEq P]

open PortZero (Hold Market Account)
open PortRecordBank (Trees)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
open PortDeadlineMerge (key)
variable {trees : Trees} {s : Store F}


def sampleW (h : Plan t u R x r a) (v : PortEpoch.Later.Selection.Scope a) : BoardCalendar.Sample F P :=
  ⟨BoardCalendar.init a,none,PortRefresh.rows u.n a,PortRefresh.cols u.n a,
    h.perm.1,h.perm.2,v.sparse⟩

theorem Wired.marketW (h : Wired t u R a x y)
    (p₀ : Plan t u R x r a) (v : PortEpoch.Later.Selection.Scope a) (dir : a.Oriented)
    (b : Filled t u R x a none trees) :
    Market a (queueBase t u) u.n trees y := by
  constructor
  · intro row
    have origin := b.bank true row
    have mem := (b.safe true row).transport (b:=y.index) (frame':=PortRefresh.fence (physical u.n) R)
      (Nat.le_refl _) (fun i lo _ edge=>h.keep _ (by omega) (by
        unfold PortRefresh.fence PortRefresh.heap at edge
        unfold output stop;omega)) (fun _=>id)
    refine ⟨PortZero.fromBankW (sample:=sampleW p₀ v) b.toBanks dir v row,?_,?_⟩
    · rw [h.roots];exact ⟨_,_,mem.resident⟩
    exact origin.ordered.imp_of_mem (by
      intro i j mi mj old
      rw [h.prices (origin.present mi).1,h.prices (origin.present mj).1];exact old)
  intro row
  apply Nat.le_trans (b.bank true row).height
  apply Nat.succ_le_succ
  apply FiveIndexCost.monotone
  apply Nat.le_trans (List.length_filter_le _ _)
  change (PortRefresh.rows u.n a++PortRefresh.cols u.n a).length≤_
  rw [p₀.same.length_eq]
  have pos := p₀.space.legal
  have hi : 0<physical u.n := by unfold physical;omega
  exact Nat.le_trans (axes p₀) (Nat.le_mul_of_pos_right _ hi)


#print axioms Wired.marketW
end PortStrips

