import PortShadowTick
import PortRefreshShift
/-! Connect the dense price pass to physical controllers, leaving the
mutable endpoint-height payload and all armed descriptors invariant. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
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
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}

theorem SignedAt.transport (p : Signed u.n R x a w)
    (bound : ∀i∈a.shelf.axes,i<physical u.n)
    (frame : ∀i,R+282*physical u.n≤i→i<R+284*physical u.n→y.value i=x.value i) :
    Signed u.n R y a w := by
  intro i k
  have := bound _ k
  rw [←p _ k]
  unfold key ptr base
  rw [frame _ (by omega) (by omega),frame _ (by omega) (by omega)]

theorem afterPulse (h : Circuit t u R d S v s x r (q.tick δ) xs archive sc A rs E
      (f.shift δ) (w.tick f.desk f.mark δ) z₀)
    (p : Plan t u R x r (f.shift δ).desk) (wide : 128≤header t)
    (prior : Signed u.n R x f.desk w) (pay : key x 10=δ) :
    ∃ y,Runs sc u (update t) x y (fee u.n) ∧ Frame x y (base u.n R) (physical u.n) ∧
      Circuit t u R d S v s y r (q.tick δ) xs archive sc A rs E
        (f.shift δ) (w.tick f.desk f.mark δ) z₀ ∧
      Plan t u R y r (f.shift δ).desk ∧ key y 10=δ ∧
      Signed u.n R y (f.shift δ).desk (w.tick f.desk f.mark δ) := by
  obtain ⟨y,j,m,b,dy,out⟩ := updateRun sc p wide h.tags (w:=w) prior pay
  exact ⟨y,j,m,PortRefresh.keepPrices h wide (fun i hi=>m.ix i (by omega)) m.field m.res,b,dy,out⟩

#print axioms SignedAt.transport
#print axioms afterPulse

end PortShadow
