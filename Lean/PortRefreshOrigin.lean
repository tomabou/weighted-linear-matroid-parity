import PortRefreshCarry
import PortRolePrime
/-! One instruction stream converts every short record panel, including
the paid first activation, into a width-N price map for all later folds. -/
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
open PortLaunch.Records (base)
variable {D : Job F P} {cost : Cmd} {orig : Ctrl F P} {δ : Lex P}
  {prior : PortRosterBootPC.Ready t cost D orig}

abbrev Copied (t : Table) (D : Job F P) (x y : Ctrl F P) :=
  During D.N (queueBase t D.u) D.N x y

theorem copyPrices (h : PortRole.Plan t D R a x) (p : Copied t D x y) :
    Prices t D.u y a := by
  intro i m
  have mem := h.layout.mem_iff.mpr m
  have e := h.payload.height i mem
  have small := PortRole.labelBound D i mem
  have lo : 2*i+1<D.N := by unfold Job.N;omega
  change PortDeadlineMerge.key x (base t D+2*i)=a.s.g.h i at e
  rw [←e]
  unfold PortDeadlineMerge.key ptr base
  rw [p.low _ (by omega),show queueBase t D.u+2*i+1=queueBase t D.u+(2*i+1) by omega,
    p.low _ lo,←Nat.add_assoc]

theorem copySigned (h : Signed D x) (p : Copied t D x y) : Signed D y := by
  have high : 16+3*D.N≤queueBase t D.u := by unfold Job.N queueBase flags archive;omega
  intro i mi
  rw [p.vals _ (.inl (by unfold Job.bank;omega)),p.vals _ (.inl (by unfold Job.bank;omega))]
  exact h i mi

theorem copyLabels (h : PortRole.Plan t D R a x) (p : Copied t D x y) (wide : 128≤header t) :
    Words D.u.n R y a := by
  have span := h.span wide
  intro i m
  rw [p.fix _ (by unfold bank;omega)]
  exact h.words _ m

theorem rebase (h : PortRole.Plan t D R a x) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (carry t) x y (52*D.N+28) ∧ Copied t D x y ∧
      Prices t D.u y a ∧ Words D.u.n R y a := by
  obtain ⟨y,g,p⟩ := carryRun D.sc h.space.toLayout h.dim
  exact ⟨y,g,p,copyPrices h p,copyLabels h p wide⟩

theorem activated (h : PortRole.Primed prior δ x i j trees) (wide : 128≤header t) :
    ∃ y,Runs D.sc D.u (carry t) x y (52*D.N+28) ∧ Copied t D x y ∧
      Prices t D.u y (PortRole.afterDesk prior δ i j) ∧
      Words D.u.n (orig.index 2) y (PortRole.afterDesk prior δ i j) ∧
      PortClip.AfterWake prior δ y i j ∧ PortClockShift.pair y=(i,j) ∧ Signed D y := by
  obtain ⟨y,g,p,a,b⟩ := rebase h.panel wide
  refine ⟨y,g,p,a,b,keepPrices h.circuit wide (fun _ l=>p.fix _ (by omega)) p.field p.res,
    ?_,copySigned h.signed p⟩
  unfold PortClockShift.pair
  rw [p.fix _ (by decide),p.fix _ (by decide)]
  exact h.pair

#print axioms copyPrices
#print axioms copySigned
#print axioms copyLabels
#print axioms rebase
#print axioms activated

end PortRefresh
