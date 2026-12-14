import PortRefreshRun
/-! Recurrent controller entry, with no restrictions on the history of
folds, the current allocation or individual label values. -/
namespace PortRefresh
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
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}

theorem Frame.exterior (h : Frame t u R x y) (wide : 128≤header t) :
    Protected t u R x y := by
  have := PortScanArena.band u.n R
  refine ⟨fun _ a b c=>h.keep _ (by omega) b (by unfold queue;omega),
    fun i _=>congrFun h.field i,fun i _ l=>h.vals i (.inl (by unfold heap;omega)),h.res⟩

theorem Frame.roles (h : Frame t u R x y) (a : Arena t u R x) (wide : 128≤header t) :
    PortRole.Same u.n R x y := by
  have := PortRole.space a wide
  have := PortScanArena.order t u
  intro i l b
  unfold bank at l b
  exact h.keep _ (by omega) (by omega) (by unfold queue;omega)

theorem Frame.tags (h : Frame t u R x y) (a : Arena t u R x) (wide : 128≤header t) :
    ∀ i,mark u.n R≤i → i<mark u.n R+9*physical u.n → y.index i=x.index i := by
  have := PortRole.space a wide
  have := PortScanArena.order t u
  intro i l b
  unfold mark at l b
  exact h.keep _ (by omega) (by omega) (by unfold queue;omega)

theorem Frame.prices (fr : Frame t u R x y) (h : Plan t u R x r a) (wide : 128≤header t) :
    Prices t u y a := by
  have geo := h.geo wide
  intro i m
  have small := h.bound i m
  rw [←h.prices _ m]
  unfold PortDeadlineMerge.key ptr
  rw [fr.vals _ (.inl (by unfold heap;omega)),fr.vals _ (.inl (by unfold heap;omega))]

theorem run (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (wide : 128≤header t) (old : Words u.n R x f.desk)
    (prices : Prices t u x f.desk) (cap : Option (Lex P)) :
    ∃ y, ∃ trees : Trees, Runs sc u (redraw t) x y (300*physical u.n*packet t u.n) ∧
      Frame t u R x y ∧ Filled t u R y f.desk cap trees ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Words u.n R y f.desk ∧ Prices t u y f.desk := by
  have plan := initial h old prices
  obtain ⟨y,trees,c,e,b⟩ := plan.run wide cap sc
  exact ⟨y,trees,c,e,b,h.keep (e.exterior wide) (e.tags h.arena wide),
    old.copy (e.roles h.arena wide) plan.bound,e.prices plan wide⟩

#print axioms Frame.exterior
#print axioms Frame.roles
#print axioms Frame.tags
#print axioms Frame.prices
#print axioms run

end PortRefresh
