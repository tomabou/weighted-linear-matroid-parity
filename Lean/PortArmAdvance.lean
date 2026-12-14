import PortArmEncounter
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Register the *allocated* fresh pair, not an unrelated hypothetical
vacancy. Both the dual open phase and the renamed chronological incidence
journal are transported to exactly the same physical labels. -/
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
variable {l p R : Nat}


open PortArm (Directory Marked Window)
open PortArm.Donor (Stage Tagged Parcel)
open PortChart.Exit.Sweeper (Complete)
open PortChart.Exit.Sweeper.Evict (roster Trace Stable paired observed)
open PortChart.Exit (Network Books)
open ForestLine.Executable.Desk (Response)
open PortScanArena (location)
open StencilPort (header)
open PortPulseRetire (retired)
variable {ds : List Nat} {post : Store F} {w : Books P} {γ : Nat}

open PortPrefix (size spent diff Extends)
open PortTracked (front back body)
open PortNativePC (install beginAt segment)
open PortDispatchSteps (total)
open PortController (step)
open PortPulseRetire (edge)
variable {reject ret done c deg : Nat} {left right gap tail : Program} {price : Cmd}
open PortPulse (Archive Names waiting book renameAt)
open PortChart.Exit (OpenPhase)
open PortChart.Exit.Sweeper (Clear)
variable {archive : Archive}

open ForestLine.Executable (Fork)
open PortChart.Exit (Free)

theorem advanceAt {t b : Nat} (phase : OpenPhase sc u f w) (clean : Clear f)
    (names : Names n f archive) (hit : f.desk.meet=some (i,j))
    (same : f.desk.ancestorAt i=f.desk.ancestorAt j)
    (fresh : f.desk.shelf.Fresh (f.desk.tag (f.desk.indexedFork i j) t b)) :
    let z := f.fuseAt i j t b
    let a := f.desk.indexedFork i j
    let note := renameAt n archive f.desk a
    OpenPhase sc u z (w.fuse f i j t b) ∧ Names n z note := by
  intro z a note
  let rd := phase.base.armed.ready
  let live := rd.live
  have mk : Fork live.family i j a := live.forkRead hit same
  have plan := live.book.plan (b:=live.family) rfl rfl mk (live.free fresh)
  obtain ⟨r,stem⟩ := phase.base.plain.indexed live hit same
  obtain ⟨equ,legal⟩ := clean.structural phase hit same
  let arrive (e : Response) : Frontline F P :=
    ⟨e.apply f.desk a t b,e.next f.desk a b f.mark,f.pool⟩
  have rew : z=arrive .fuse := congrArg arrive equ
  obtain ⟨base,forward⟩ := phase.base.fuseAt hit same fresh
  refine ⟨⟨base,?_,forward phase.forward,phase.even,?_⟩,?_⟩
  · rw [rew]
    exact phase.free.fold live phase.base.escrow.toNetwork rd.table rd.side phase.base.plain
      mk (live.found hit).2.2 fresh
  · rw [rew]
    have basis : (arrive .fuse).desk.shelf.B=f.desk.shelf.B := (f.desk.shelf.basis _).1
    rw [basis];exact phase.positive
  · rw [rew]
    exact names.collapse live mk fresh plan stem legal

variable (h : Encounter t u R d S v s x r q xs archive sc A rs E f w i j)
include h

theorem Encounter.inherited (k : Nat) : ∃ p,(site q f i j k).stem=some p := by
  obtain ⟨p,stem⟩ := h.phase.base.plain.indexed h.session.armed.ready.live h.hit h.same
  refine ⟨p,?_⟩
  change q.desk.s.before (f.desk.indexedFork i j)=some p
  rw [h.session.desk];exact stem

theorem Encounter.advance (stock : xs=k::ys) :
    let z := f.fuseAt i j (2*k) (2*k+1)
    let note := renameAt (lines u.m u.n) archive f.desk (f.desk.indexedFork i j)
    OpenPhase sc u z (w.fuse f i j (2*k) (2*k+1)) ∧ Names (lines u.m u.n) z note := by
  subst xs
  have fresh := (h.prepared.loaded.stock.toReady.fresh (f.desk.indexedFork i j)).1
  rw [h.session.desk] at fresh
  exact advanceAt h.phase h.clear h.names h.hit h.same fresh

#print axioms advanceAt
#print axioms Encounter.inherited
#print axioms Encounter.advance
end PortClip
