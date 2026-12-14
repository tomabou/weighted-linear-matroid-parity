import PortStripsWire
import PortZeroBank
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


def sample (h : Plan t u R x r a) (v : a.LiveState sc) : BoardCalendar.Sample F P :=
  ⟨BoardCalendar.init a,none,PortRefresh.rows u.n a,PortRefresh.cols u.n a,
    h.perm.1,h.perm.2,v.sparse⟩

theorem axes (h : Plan t u R x r a) : a.shelf.axes.length≤physical u.n := by
  have sub : a.shelf.axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (h.bound _ m)
  have size := ParityDefect.subset_bound h.clear sub
  rw [List.length_range] at size;exact size

theorem Wired.market (h : Wired t u R a x y)
    (p₀ : Plan t u R x r a) (v : a.LiveState sc) (dir : a.Oriented)
    (b : Filled t u R x a none trees) :
    Market a (queueBase t u) u.n trees y := by
  constructor
  · intro row
    have origin := b.bank true row
    have mem := (b.safe true row).transport (b:=y.index) (frame':=PortRefresh.fence (physical u.n) R)
      (Nat.le_refl _) (fun i lo _ edge=>h.keep _ (by omega) (by
        unfold PortRefresh.fence PortRefresh.heap at edge
        unfold output stop;omega)) (fun _=>id)
    refine ⟨PortZero.fromBank (sample:=sample p₀ v) b.toBanks dir v row,?_,?_⟩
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

theorem Wired.account (g : Wired t u R a x y) (wide : 128≤header t)
    (h : Plan t u R x r a) (b : Filled t u R x a none trees) (dir : a.Oriented)
    (data : Buffer t s (physical u.n) (width u.n) (directory t u.n) (tape x))
    (cells : ∀ i∈a.shelf.rows,∀ j∈a.shelf.cols, a.shelf.M i j=eval s i j) :
    Account t u R s a (queueBase t u) y := by
  have f := g.protect wide
  obtain ⟨lo,room,limit,_⟩ := h.geo wide
  have small (i) (m : i∈a.shelf.axes) : 100≤ptr (queueBase t u) i ∧ ptr (queueBase t u) i+1<R := by
    have := h.bound _ m
    unfold ptr;omega
  refine ⟨wide,f.arena h.arena,f.buffer h.arena data,?_,h.bound,
    ⟨dir,fun i m=>(small i m).1,?_,?_,?_,fun i l j m=>(cells i l j m).symm⟩⟩
  · rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover u.n)
  · intro i m
    obtain ⟨a₀,a₁⟩ := small i m
    exact (g.early a₀ (by omega)).trans (b.words.read i (h.same.symm.subset m)).1
  · intro i m
    obtain ⟨a₀,a₁⟩ := small i m
    exact (g.early (by omega) a₁).trans (b.words.read i (h.same.symm.subset m)).2.1
  intro i m
  exact (g.prices (small i m).1).trans (h.prices _ m)

#print axioms Wired.market
#print axioms Wired.account
end PortStrips
