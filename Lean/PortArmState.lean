import PortArmStage
import PortPulseRetire
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Restoring search-session state after a batch of two-sided retirements.
Only the spent cursor pair, below the archive, is excluded from the frame. -/
namespace PortClip
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRoster (Layout Encoded Roster Shows)
open PortRoster.Stem (encode)
open PortRosterFuse (Staged clip)
open PortClipVacant (Pair Zero)
open ForestLine (Touch)
open PortPivot (Bid)
open PortBill (physical lines)
open PortFreshPairs (demand)
open PortFreshBank (Loaded Session Meter)
open PortRawPath (Resident)
open PortWalkPath (Prepared)
open PortLedger (Record)
open TensorBlocks (Table)
open ForestLine.Executable (Frontline Desk Shelf Clip Cutout)
open BoardCalendar (Log History)
open FiveStore (Store eval)
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n : Nat} {R C xs ys : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ z₁ : Record} {q b : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f g : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels}

open PortScanArena (Guard Arena mark)
open RollKernel (Recipe)
open FiveBound (width)
open PortRankLedger (Added)
variable {l p : Nat}


open PortArm.Donor (Restored)
open PortScanArena (order)
open StencilPort (header)
open PortPulseRetire (retired)
open PortChart.Exit.Sweeper.Evict (Trace)
variable {ds : List Nat} {post : Store F} {c : Nat} {v' : PortPrefix.Book F P}

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem retiredResident (h : Resident t u d S R C v s x r)
    (out : Restored t u post x y) (after : PortPivotBook.held u.n v' post) :
    Resident t u d S R C v' post y r := by
  have b := order t u
  have hi : extent t u+physical u.n≤x.index (header t+1) := h.layout.room
  have m := out.base
  have man := h.banks.manifest.move (y:=y) (fun i l m=>out.same i l (by omega))
  have tr := h.banks.tracked.move (y:=y)
    (fun i g=>out.same _ (by omega) (by omega)) (fun i g=>out.same _ (by omega) (by omega))
  refine ⟨⟨tr,man,Nat.le_trans h.banks.room m⟩,out.live,after,out.res.trans h.empty,
    ⟨out.live.live.dim,man.pairs,h.layout.small,Nat.le_trans h.layout.room m⟩,?_,h.all⟩
  intro i g
  have lt : i<physical u.n := g
  exact (out.same _ (by omega) (by omega)).trans (h.data i g)

omit [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] [DecidableEq F] in
theorem retiredLoaded (h : Loaded t u z₁ q x ys) (out : Restored t u post x y) :
    Loaded t u z₁ q y ys := by
  have b := order t u
  have m := out.base
  have hi := h.space.high
  refine ⟨⟨⟨out.live.live.dim,?_,h.space.small,Nat.le_trans h.space.room m⟩,
    ?_,Nat.le_trans hi m,h.space.even,h.space.legal⟩,?_,h.stock⟩
  · exact (out.same _ (by omega) (by omega)).trans h.space.pairs
  · exact (out.same _ (by omega) (by omega)).trans h.space.rank
  exact h.stored.keep (fun _ l r=>out.same _ (by omega) (by omega))

omit [DecidableLE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem After.retire (h : After t u d S v s x y r q k ys z₁ sc A rs E f i j)
    (out : Restored t u post y z) (tr : Trace (width u.n) s ds post c)
    (eq : eval post=eval s) :
    After t u d S (retired v ds c) post x z r q k ys z₁ sc A rs E f i j := by
  have active := h.prepared
  have old := (PortPulseRetire.actual tr active.resident.old).1
  have fresh := retiredLoaded active.loaded out
  have g := h.session
  refine ⟨⟨retiredResident active.resident out old,fresh,active.meter,?_⟩,
    ⟨g.desk,g.armed,fresh,g.meter,g.cover,g.reverse⟩,h.path,h.progress,?_,
    h.guard.trans out.guard,out.val.trans h.value,out.res.trans h.result⟩
  · rw [eq];exact active.matrix
  rw [eq];exact h.zero

#print axioms retiredResident
#print axioms retiredLoaded
#print axioms After.retire
end PortClip
