import PortScrubRetain

/-! End-to-end physical scrub controller. The static 2048N budget is
paid by the enclosing press even when the real edit stream is empty. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}

def cmd (t : Table) := build t ;;ₚ execute t

theorem play : PortCue.SweepPlayer (u:=u) (sc:=sc) (A:=A) (rs:=rs) (E:=E) t (cmd t) := by
  intro R d S v s x r q stock archive f w h wide silent old
  obtain ⟨y,ds,prep,a,roles,sorted⟩ := buildRun h wide old
  obtain ⟨z,out,finish,written,plays,trail,clear,ok⟩ := driverRun a silent sorted
  have le := h.prepared.loaded.space.legal
  refine ⟨z,out,(prep.seq finish).mono (by unfold physical;omega),plays,?_⟩
  intro paid
  obtain ⟨q',result,path⟩ := written.retain a trail plays ok paid
  exact ⟨q',result,path,clear,written.roles a trail roles⟩

#print axioms play

end PortScrub
